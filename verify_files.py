from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
lines=(root/'SHA256SUMS.txt').read_text('utf8').splitlines()
for line in lines:
    target,name=line.split('  ',1)
    h=sha256()
    with (root/name).open('rb') as f:
        for buf in iter(lambda:f.read(1048576),b''):h.update(buf)
    if h.hexdigest()!=target:raise SystemExit(f'Mismatch in {name}')
print(f'PASS. {len(lines)} files matched SHA-256.')
