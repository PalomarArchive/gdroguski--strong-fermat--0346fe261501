"""Common paths, pinned inputs and the Lake build entry point."""
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE/'inputs/strong-fermat'
BASE = HERE/'inputs/upstream'
BUILD = HERE/'.lake/build/lib/lean'
PACKAGES = HERE/'.lake/packages'
TOOL = Path(os.environ.get("LEAN_BIN") or
            Path(subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, text=True).strip())/"bin")
OAI = 'd8a83e95f2784780115951f4e26343f0de305676'
LIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
ENV = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[BUILD,*sorted(PACKAGES.glob('*/.lake/build/lib/lean'))])),
           PATH=str(TOOL)+os.pathsep+os.environ['PATH'])

def port(rel, s):
    if rel.endswith('/Beal/Jets/FontaineWitt.lean'):
        s = s.replace('import Mathlib.RingTheory.Perfectoid.FontaineTheta',
                      'import Mathlib.RingTheory.Perfectoid.FontaineTheta\nimport Mathlib.RingTheory.AdicCompletion.Functoriality')
    if rel.endswith('/Beal/PrimeEstimate/Right.lean'):
        s = s.replace('public import Mathlib.NumberTheory.Chebyshev',
                      'public import Mathlib.NumberTheory.Chebyshev\nimport Mathlib.MeasureTheory.Function.Floor')
    if rel.endswith('/Tensor/Diagonal/HostCargo.lean'):
        s = s.replace('public import Mathlib.Data.Prod.Lex',
                      'public import Mathlib.Order.Prod.Lex.Basic\nimport Mathlib.Data.Finset.Max')
    if rel.endswith('/Schanuel/TensorHeight/Weights.lean'):
        s = s.replace('exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩',
                      'exact Submonoid.isMulFG_iff.mpr ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩')
        s = s.replace('obtain ⟨s, hs⟩ := fg_cut w fg',
                      'obtain ⟨s, hs⟩ := Submonoid.isMulFG_iff.mp (fg_cut w fg)')
    if rel.endswith('/Beal/PrimeEstimate/Disk.lean'):
        s = s.replace('import Mathlib.Analysis.Complex.HasPrimitives',
                      'import Mathlib.Analysis.Complex.HasPrimitives\nimport Mathlib.Analysis.Complex.RemovableSingularity')
    if rel.endswith('/Beal/Segre/Grid.lean'):
        s = s.replace('fun_prop (disch := simp; positivity)',
                      'fun_prop (disch := simp only [mul_zero, sub_zero, add_zero] <;> positivity)')
    if rel.endswith('/Beal/PrimeEstimate/Laplace.lean'):
        s = s.replace('import Mathlib.Analysis.Calculus.ParametricIntegral',
                      'import Mathlib.Analysis.Calculus.ParametricIntegral\nimport Mathlib.Analysis.SpecialFunctions.ImproperIntegrals')
    if rel.endswith('/Arith/Local/Basic.lean'):
        s = s.replace('Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,',
                      'Valuation.norm_def]\n  change ((Valuation.RankOne.hom Valued.v (Valued.v.restrict x) : NNReal) : ℝ) = _\n  rw [PadicComplex.RankOne.hom_eq_embedding,')
    if rel.endswith('/Schanuel/TensorHeight/FiniteGeneration.lean'):
        s = s.replace('obtain ⟨s, rfl⟩ := hP','obtain ⟨s, rfl⟩ := Submonoid.isMulFG_iff.mp hP')
    if rel.endswith('/Shared/Batcher.lean'):
        s = s.replace('public import Mathlib.Data.Nat.Bitwise',
                      'public import Mathlib.Data.Nat.Bitwise\nimport Batteries.Data.Nat.Bitwise.Lemmas')
    if rel.endswith('/Beal/Cone/Geometry.lean'):
        s = s.replace('import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry',
                      'import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry\nimport Mathlib.Analysis.SpecialFunctions.Sqrt')
    if rel.endswith('/Transcendence/Arith/Place/Defs.lean'):
        s = s.replace('AddMonoid.fg_of_addGroup_fg', 'inferInstance')
    if rel.endswith('/Transcendence/Arith/Place/Value.lean'):
        s = s.replace('simp [WithZero.exp]', 'rw [WithZero.log_exp]')
    return s


if __name__ == "__main__":
    subprocess.run([sys.executable, "-EB", "provenance.py"], cwd=HERE, check=True)
    subprocess.run(["lake", "build", *(sys.argv[1:] or ["AllPrimes"])], cwd=HERE, check=True)
