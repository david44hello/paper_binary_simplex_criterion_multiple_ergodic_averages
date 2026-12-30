-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.OdometerModel

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Theorem 5.1 (`sim:thm:strictsimplex`), full statement including optional scalar sublattice
separation `m ≥ 1`:
for `k ≥ 2` and `m ≥ 1`, given the one-map `L²` maximal inequality, `ℤ^k` ergodic decomposition,
the Frej–Huczek/Weiss uniquely ergodic zero-dimensional model theorem, and Birkhoff's `L¹` bound,
`P_k` is equivalent to almost sure convergence of the simplex averages under every free strictly
ergodic binary subshift `(K, ν)` of zero topological entropy satisfying the sparse digit-sum zero
entropy bounds of Theorem 4.1 (and optionally supported on a single random translate of `m ℤ^k`). -/
theorem theorem_5_1 {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound) :
    Pk k ↔
      ∀ (K : Set (BinField k)) (ν : Measure (BinField k)),
        IsStrictlyErgodicSubshift k K ν →
        IsFreeSubshift k K →
        ZeroTopoEntropy k K →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        SupportedOnSublattice k m ν →
        ConvergesAE ν (simplexAvg k) := by
  constructor
  · intro hpk K ν hse _ _ _ _ _
    exact (theorem_3_1_stationary (by omega : 1 ≤ k)).mp hpk ν hse.2.2.1
  · intro htest
    by_contra hfail
    obtain ⟨K, ν, hse, hfree, htopo, hzero, hsparse, hsub, hnotconv⟩ :=
      exists_strictly_ergodic_binary_witness hk hm hmax hdec hfhw hbirk hfail
    exact hnotconv (htest K ν hse hfree htopo hzero hsparse hsub)

end SimplexParity
end
