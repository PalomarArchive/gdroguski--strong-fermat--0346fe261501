#!/usr/bin/env python3
"""Check all three conditional endpoints with the pinned spectral statement.
The 41 source modules are staged in a fresh directory. Two local fibre modules
replace the upstream specialization with interval endpoint 3. This script
does not compile the large upstream proof of Spectral.inequality.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
REV = 'd8a83e95f2784780115951f4e26343f0de305676'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'


def port(name, text):
    # Three proof lines only, after validating original source hashes.
    prefix = 'OAI/NumberTheory/Transcendence/Arith/Place/'
    if name == prefix + 'Defs.lean':
        if text.count('AddMonoid.fg_of_addGroup_fg') != 2:
            raise ValueError('Unexpected instance syntax')
        text = text.replace('AddMonoid.fg_of_addGroup_fg', 'inferInstance')
    if name == prefix + 'Value.lean':
        if text.count('simp [WithZero.exp]') != 1:
            raise ValueError('Unexpected WithZero syntax')
        text = text.replace('simp [WithZero.exp]', 'rw [WithZero.log_exp]')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, required=True,
                        help='a prebuilt Mathlib 4.35.0 project .lake/packages directory')
    parser.add_argument('--oai-lean', type=Path, help='optional local OpenAI math lean/ directory')
    parser.add_argument('--lean', default='lean', help='Lean executable (default uses PATH)')
    parser.add_argument('--external', action='store_true',
                        help='also audit the three exported targets with con-ron')
    args = parser.parse_args()
    packages = args.packages.resolve()
    mathlib = packages / 'mathlib'
    paths = sorted(p for p in packages.glob('*/.lake/build/lib/lean') if p.is_dir())
    if not (mathlib / '.lake/build/lib/lean/Mathlib/NumberTheory/Padics/Complex.olean').exists():
        raise SystemExit('Missing Mathlib build. Fetch its cache first.')
    if (mathlib / '.git').exists():
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib, text=True).strip()
        if head != MATHLIB:
            raise SystemExit('The Mathlib checkout does not match the pinned commit.')
    manifest = json.loads((HERE / 'upstream41.json').read_text())
    if manifest['commit'] != REV:
        raise SystemExit('Unexpected upstream commit.')
    files = manifest['files']
    print('OpenAI math', REV, 'modules', len(files), flush=True)
    with TemporaryDirectory(prefix='fermat-bridge-') as name:
        work = Path(name)
        (work / 'lean-toolchain').write_text('leanprover/lean4:v4.35.0\n')
        version = subprocess.check_output([args.lean, '--version'], cwd=work, text=True)
        if 'version 4.35.0,' not in version:
            raise SystemExit('Expected Lean v4.35.0')
        print(version.strip(), flush=True)
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(map(str, [work, *paths]))

        def stage(rel):
            if not (rel.startswith('OAI/') and rel.endswith('.lean') and '..' not in rel):
                raise ValueError(f'Unexpected module path: {rel}')
            if args.oai_lean:
                data = (args.oai_lean / rel).read_bytes()
            else:
                data = subprocess.check_output([
                    'curl', '--fail', '--silent', '--show-error', '--location',
                    '--max-time', '60', '--retry', '2', '--max-filesize', '1000000',
                    f'https://raw.githubusercontent.com/openai/math/{REV}/lean/{rel}'])
            if sha256(data).hexdigest() != files[rel]:
                raise ValueError(f'Upstream hash mismatch: {rel}')
            out = work / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(port(rel, data.decode()).encode())

        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(stage, files))
        print('Upstream SHA-256 checks passed', flush=True)
        local = [HERE.parent / 'lean-standalone' / 'StrongFermat.lean']
        local += [HERE / (k+'.lean') for k in ('IntervalLocal', 'IntervalGlobal',
                                                'FermatBridge', 'VerifiedSpectral')]
        for path in local:
            shutil.copyfile(path, work / path.name)
        for rel in [*files, *(p.name for p in local)]:
            print('Checking', rel, flush=True)
            opts=[] if rel in files else ['-DwarningAsError=true']
            subprocess.run([args.lean, '-j2', *opts, '-o', rel[:-5]+'.olean', rel],
                           env=env, cwd=work, check=True)
        if args.external:
            prefix = subprocess.check_output([args.lean, '--print-prefix'], cwd=work,
                                             env=env,text=True).strip()
            env['PATH']=prefix+'/bin'+os.pathsep+env['PATH']
            auditor=HERE.parent/'lean-standalone'/'audit_export.py'
            endpoints=['StrongFermatBridge.'+x+'_of_spectral' for x in
                       ('norm_ge_eleven','norm_form','power_difference')]
            subprocess.run(['bash','-euo','pipefail','-c',
                            'leanexport VerifiedSpectral -- "$@" | python3 -EB "$0" "$@" | con-ron --verified --jobs=1 /dev/stdin',
                            str(auditor),*endpoints],check=True,cwd=work,env=env)
    print('PASS. Each endpoint assumes Spectral.SpectralInequality.')
    print('The all-prime norm endpoint also assumes SmallCase 5 and SmallCase 7.')


if __name__ == '__main__':
    main()
