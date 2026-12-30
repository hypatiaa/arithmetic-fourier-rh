"""Refresh optional Lean source hints from public, hash-matched checkout files."""
from pathlib import Path
import hashlib, json, re, sys
from collections import defaultdict
from urllib.parse import unquote
here = Path(__file__).resolve().parent
catalog = json.JSONDecoder().raw_decode((here/'est-catalog.js').read_text('utf8').split('const ESTCatalog = ')[1].lstrip())[0]
sources, decl = {}, {}
names = defaultdict(list)
for key,r in catalog['records'].items():
    m = re.fullmatch(r'https://github.com/hypatiaa/(FVLT|arithmetic-fourier-rh)/blob/[^/]+/(.+\.lean)#L(\d+).*', r.get('source',''))
    if not m: continue
    root = Path(sys.argv[1]) if m[1]=='FVLT' else here.parent
    path = root/unquote(m[2])
    if not path.resolve().is_relative_to(root.resolve()) or not path.is_file(): continue
    if path not in sources:
        raw = path.read_bytes()
        sources[path] = ({hashlib.sha256(b).hexdigest() for b in (raw,raw.replace(b'\r\n',b'\n'))},raw.decode('utf8').splitlines())
    hashes,lines = sources[path]
    if r.get('sourceSha256') not in hashes: continue
    name = r['name'].split('.')[-1]
    i = int(m[3])-1
    if not (0<=i<len(lines)) or name not in lines[i]: continue
    decl[key] = path,i,name
    names[name].append(key)
# Resolve explicit module names through local imports of hash-matched sources.
direct = {}
for path,_,_ in decl.values():
    if path not in direct:
        direct[path] = {line.split()[1] for line in sources[path][1]
                        if line.startswith('import ') and len(line.split()) == 2}
reachable = {}
for path in direct:
    seen = set()
    pending = list(direct[path])
    while pending:
        name = pending.pop()
        if name in seen or '.' in name:
            continue
        seen.add(name)
        pending.extend(direct.get(path.parent/(name+'.lean'), ()))
    reachable[path] = seen - {path.stem}

refs = {}
for key,(p,i,name) in decl.items():
    lines=sources[p][1]
    imports={s.split()[1].split('.')[-1] for s in lines if s.startswith('import ') and len(s.split())>1}
    body=[]
    for line in lines[i+1:]:
        if line.strip() and not line[0].isspace(): break
        body.append(line.split('--')[0])
    hits=set()
    for token in re.findall(r"[\w']+(?:\.[\w']+)*",re.sub(r'/-.*?-/|".*?"','', '\n'.join(body),flags=re.S)):
        parts=token.split('.')
        candidates=[]
        for other in names.get(parts[-1],[]):
            q,j,_=decl[other]
            if not ((q==p and j<i) or (q.parent==p.parent and (q.stem in imports or (len(parts)==2 and q.stem in reachable[p])))):continue
            if len(parts)>1 and parts[-2]!=q.stem:continue
            candidates.append(other)
        if len(candidates)==1:hits.add(candidates[0])
    if hits: refs[key]=sorted(hits)
print(len(decl),'matched declarations,',sum(map(len,refs.values())),'source references')
if not refs:sys.exit('No matches. Check public checkout.')
(here/'spatial-refs.js').write_text('// Source references, not kernel dependency certificates.\nwindow.AtlasSourceRefs='+json.dumps(refs,sort_keys=True,indent=1)+';\n','utf8',newline='\n')
