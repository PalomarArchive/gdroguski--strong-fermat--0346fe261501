"""Replay local modules and independently check the named proof exports."""
from build import HERE, BUILD, PROJECT, ENV, TOOL
import argparse, subprocess, sys
from pathlib import Path

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("module")
    parser.add_argument("targets", nargs="+")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if not (BUILD/(args.module + '.olean')).is_file():
        sys.exit("Run lake build first")
    if args.replay:
        subprocess.run([TOOL/'leanchecker','--verbose',args.module],cwd=BUILD,env=ENV,check=True)
    auditor = PROJECT/'lean-standalone/audit_export.py'
    subprocess.run(['bash','-euo','pipefail','-c',
        'leanexport "$0" -- "${@:2}" | python3 -EB "$1" "${@:2}" | con-ron --verified --jobs=2 /dev/stdin',
        args.module,str(auditor),*args.targets],cwd=BUILD,env=ENV,check=True)
    print("Independent verification passed",args.module,*args.targets)

if __name__ == '__main__':main()
