-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Theorem51
public import Simplex.SkewSupply

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Theorem 5.2 (`sim:thm:simplexslabs`):
fix `k ≥ 2` and `R ≥ 1`. Given the one-map `L²` maximal inequality, `ℤ^k` ergodic decomposition,
the Frej–Huczek/Weiss uniquely ergodic zero-dimensional model theorem, and Birkhoff's `L¹` bound,
`P_k` is equivalent to almost sure convergence of the simplex averages under every free strictly
ergodic binary subshift `(K, ν)` of zero topological entropy satisfying the sparse digit-sum zero
entropy bounds of Theorem 4.1 AND carrying independent fair bits on every set `S ⊆ ℤ^k`
satisfying the thin-projection bound (5.1) `ThinProj k R S`. -/
theorem theorem_5_2 {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound) :
    Pk k ↔
      ∀ (K : Set (BinField k)) (ν : Measure (BinField k)),
        IsStrictlyErgodicSubshift k K ν →
        IsFreeSubshift k K →
        ZeroTopoEntropy k K →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        (∀ S : Set (Lat k), ThinProj k R S → IndepFairOn k ν S) →
        ConvergesAE ν (simplexAvg k) := by
  constructor
  · intro hpk K ν hse _ _ _ _ _
    exact (theorem_3_1_stationary (by omega : 1 ≤ k)).mp hpk ν hse.2.2.1
  · intro htest
    by_contra hfail
    obtain ⟨K₀, ν₀, hse₀, _, htopo₀, _, hsparse₀, _, hfail₀⟩ :=
      exists_strictly_ergodic_binary_witness hk (m := 1) le_rfl hmax hdec hfhw hbirk hfail
    obtain ⟨K, ν, hse, hfree, htopo, hzero, hsparse, hfair, hnotconv⟩ :=
      exists_thinProj_fair_witness hk hR K₀ ν₀ hse₀ htopo₀ hsparse₀ hfail₀
    exact hnotconv (htest K ν hse hfree htopo hzero hsparse hfair)

end SimplexParity
end
