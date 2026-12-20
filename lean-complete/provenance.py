"""Verify the offline upstream source manifest back to the pinned Git object."""
from pathlib import Path
import hashlib, json, sys
from build import BASE, HERE, OAI, LIB, port

def git_id(kind, raw):
    return hashlib.sha1(f'{kind} {len(raw)}'.encode()+b'\0'+raw).hexdigest()

def verify(data, manifest, base):
    head=data['commit']
    if git_id('commit',head.encode()) != OAI:raise ValueError('commit mismatch')
    ids={'': head.splitlines()[0].split()[1]}
    for folder,entries in sorted(data['trees'].items(),key=lambda item:len(item[0])):
        raw=bytearray()
        for mode, name, sha in entries:
            raw.extend(f'{mode} {name}'.encode()+b'\0'+bytes.fromhex(sha))
            ids[str(Path(folder)/name)]=sha
        if git_id('tree',raw)!=ids[folder]:raise ValueError('tree mismatch '+folder)
    edits=[]
    for rel,digest in manifest['files'].items():
        raw=(base/rel if (base/rel).is_file() else HERE/rel).read_bytes()
        if git_id('blob',raw)!=ids['lean/'+rel] or hashlib.sha256(raw).hexdigest()!=digest:
            raise ValueError('source mismatch '+rel)
        expected=port(rel,raw.decode()).encode()
        if expected!=(HERE/rel).read_bytes():raise ValueError(f'Lake source mismatch {rel}')
        if expected!=raw:edits.append(rel)
    actual={p.relative_to(HERE).as_posix() for p in (HERE/'OAI').rglob('*.lean')}
    if actual!=set(manifest['files']):raise ValueError('unexpected upstream file list')
    lake=json.loads((HERE/'lake-manifest.json').read_text())
    if not any(p['name']=='mathlib' and p['rev']==LIB for p in lake['packages']):
        raise ValueError('wrong Mathlib revision')
    if manifest['commit']!=OAI:raise ValueError('wrong upstream revision')
    print('Verified upstream Git commit',OAI)
    print('Trees checked',len(data['trees']),'sources checked',len(manifest['files']))
    print('Local compatibility edits after source check',len(edits))
    print(*sorted(edits),sep='\n')

if __name__=='__main__':
    manifest=json.loads((HERE/'upstream.json').read_text())
    path=HERE/'git-trees.json'
    verify(json.loads(path.read_text()),manifest,Path(sys.argv[1]) if len(sys.argv)>1 else BASE)
