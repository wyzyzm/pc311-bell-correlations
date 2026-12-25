"""Check the entire project with Lean 4.19.0. Python >= 3.10, standard library only.
With ../Offline/ the check uses the bundled Windows compiler and Mathlib cache.
Otherwise it uses the environment of a prepared Lake project.
"""
from pathlib import Path
import sys, tempfile, re, subprocess, os, zipfile, json, concurrent.futures as futures
P = Path(__file__).resolve().parent
assets = P.parent / "Offline"
logs = P / "run-logs"
logs.mkdir(exist_ok=True)
env = os.environ.copy()
def require(b, msg):
    if not b: raise RuntimeError(msg)
def run(args, cwd=P, data=None):
    p = subprocess.run([str(x) for x in args],cwd=cwd,env=env,input=data,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    t = p.stdout.decode("utf8","replace").replace("\r\n","\n")
    require(p.returncode == 0, str(args)+"\n"+t)
    return t
def offline():
    require(sys.platform=='win32','Windows x64 is required for the offline toolchain.')
    cache=P/'.runtime'
    cache.mkdir(exist_ok=True)
    exe=cache/'lean-4.19.0-windows/bin/lean.exe'
    if not (cache/'complete.txt').is_file():
        print("Extracting Lean 4.19.0 and Mathlib",flush=True)
        with zipfile.ZipFile(assets/'lean-4.19.0-windows.zip') as z:
            z.extractall(cache)
        with zipfile.ZipFile(assets/'mathlib-cache.zip') as z:
            z.extractall(cache/'ltar')
        archives=[str(x.relative_to(cache)) for x in sorted((cache/'ltar').glob('*.ltar'))]
        require(len(archives)==2076, f"unexpected cache size {len(archives)}")
        run([assets/'leantar.exe','-x','-j','-'],cache,json.dumps(archives).encode('utf8'))
        (cache/'complete.txt').write_text('Lean v4.19.0\n',encoding='utf8')
    require(exe.is_file(),'incomplete toolchain')
    dep=[cache/'.lake/build/lib/lean']+sorted((cache/'.lake/packages').glob('*/.lake/build/lib/lean'))
    require((dep[0]/'Mathlib/Analysis/InnerProductSpace/Basic.olean').is_file(),'incomplete mathlib cache')
    return exe, dep
def build():
    if (assets/'lean-4.19.0-windows.zip').is_file():
        lean,dep=offline()
    else:
        # Lake can return relative dependency search paths. They are interpreted from P.
        lean='lean'
        dep=[Path(x).resolve() for x in run(['lake','env','printenv','LEAN_PATH']).strip().split(os.pathsep)
             if x and Path(x).resolve()!=(P/'.lake/build/lib/lean').resolve()] if os.name!='nt' else [
             Path(x).resolve() for x in run(['lake','env','powershell.exe','-NoProfile','-Command',
             '[Console]::Write($env:LEAN_PATH)']).strip().split(';') if x and Path(x).resolve()!=(P/'.lake/build/lib/lean').resolve()]
    out=Path(tempfile.mkdtemp(prefix='proof-',dir=logs))
    (out/'PC311').mkdir()
    env['LEAN_PATH']=os.pathsep.join(str(x) for x in [out,*dep])
    env.pop('LEAN_SYSROOT',None)
    version=run([lean,'--version']).strip()
    require('4.19.0' in version,version)
    info=[version]
    print(version,flush=True)
    src={x.stem:x for x in sorted((P/'PC311').glob('*.lean'))}
    pending={}
    for name,x in src.items():
        t=x.read_text('utf8')
        require(not re.search(r'\b(sorry|admit|native_decide|unsafe|sorryAx)\b|^\s*axiom\s',t,re.M),name)
        pending[name]=set(re.findall(r'^import PC311\.(\w+)',t,re.M))
    def check(x):
        mod=x.relative_to(P)
        r=run([lean,'-j2','-o',out/mod.with_suffix('.olean'),mod])
        require(not re.search(r'(error:|sorryAx|uses .sorry.)',r),r)
        msg='OK  '+mod.as_posix()
        if r.strip():msg+='\n'+r.strip()
        print(msg,flush=True)
        return msg
    done=set()
    with futures.ThreadPoolExecutor(3) as pool:
        running={}
        while pending or running:
            for name in list(pending):
                if pending[name]<=done:
                    running[pool.submit(check,src[name])]=name
                    del pending[name]
            require(running,'import cycle or missing module')
            for task in futures.wait(running,return_when=futures.FIRST_COMPLETED)[0]:
                info.append(task.result())
                done.add(running.pop(task))
    info.append(check(P/'PC311.lean'))
    text=run([lean,'-j2','Audit.lean'])
    (logs/'axioms.txt').write_text(text,'utf8')
    expected=re.findall(r'^#print axioms (\S+)',(P/'Audit.lean').read_text('utf8'),re.M)
    names=re.findall(r"^'(PC311\.[^']+)' (?:depends on axioms|does not depend on any axioms)",text,re.M)
    require(names==expected and len(set(names))==len(expected),'missing theorem in audit')
    allowed={'Classical.choice','propext','Quot.sound'}
    axs=set()
    for item in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text):
        axs.update(i.strip() for i in item.split(',') if i.strip())
    require(axs<=allowed and 'sorryAx' not in text and 'error:' not in text,str(axs))
    info.append(f'{len(src)} modules checked from source. {len(names)} public theorems audited.')
    info.append('Axioms used: '+', '.join(sorted(axs)))
    info.append('PASS')
    (logs/'build.txt').write_text('\n'.join(info)+'\n','utf8')
    print('\n'.join(info[-3:]),flush=True)
if __name__=='__main__':
    os.chdir(P)
    build()
