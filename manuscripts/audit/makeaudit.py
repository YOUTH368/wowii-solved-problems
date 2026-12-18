from pathlib import Path
import re,sys
fs=sorted(f for f in Path('.').glob('*.lean') if f.stem.startswith(tuple(sys.argv[1:] or ['Hyper','Trees','Variance'])))
lines=['import '+f.stem for f in fs]
for f in fs:
 s=f.read_text()
 ns=re.search(r'^namespace (\S+)',s,re.M)[1]
 lines.extend('#print axioms '+ns+'.'+n for n in re.findall(r'^(?:theorem|lemma) (\S+)',s,re.M))
Path('AuditExtensions.lean').write_text('\n'.join(lines)+'\n')
print(len(fs),len(lines)-len(fs))

