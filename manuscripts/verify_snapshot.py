"""Check this snapshot and its compiler records without executing Lean."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import json, re

if not __debug__:
    raise RuntimeError("Run without -O")
base = Path(__file__).resolve().parent
for row in (base / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
    digest, path = row.split('  ', 1)
    assert sha256((base / path).read_bytes()).hexdigest() == digest, path
with ZipFile(base / 'Lean-review.zip') as archive:
    for name in archive.namelist():
        if name.startswith('audit/') or name in ['Proof-map.md','Lean-review.md','Lean-index.md']:
            assert archive.read(name) == (base / name).read_bytes(), name
audit = base / 'audit'
modules, checked = set(), {}
for src in audit.glob('*.lean'):
    if src.stem == 'Smoke':
        continue
    rec = json.loads((audit / 'logs' / (src.stem+'.json')).read_bytes())
    assert rec['module'] == src.stem and rec['exit'] == 0
    assert '-DwarningAsError=true' in rec['command']
    assert rec['sha256'] == sha256(src.read_bytes()).hexdigest(), src
    log = (audit / 'logs' / (src.stem+'.log')).read_text(encoding='utf8')
    assert not re.search(r'sorryAx|error[:(]', log), src
    if src.stem.startswith('KernelCheck'):
        for key, count in re.findall(r'PASSED (\w+) (\d+)',log):
            assert key not in checked
            checked[key] = int(count)
    else:
        modules.add(src.stem)
assert modules == checked.keys() and len(modules) == 86
print('Snapshot verified', len(modules), 'modules,',sum(checked.values()),'theorem entries')
