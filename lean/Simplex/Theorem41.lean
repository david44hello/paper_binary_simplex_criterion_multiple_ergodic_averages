-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Theorem31
public import Simplex.SparsePrediction

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Theorem 4.1 (`sim:thm:simplexdigits`), full statement including optional scalar sublattice
separation `m ≥ 1` (Section 3.2 & Section 4):
given the one-map `L²` maximal inequality and `ℤ^k` ergodic decomposition, `P_k` (`k ≥ 1`) is
equivalent to almost sure convergence of the simplex averages under every ergodic stationary
binary field of zero lattice entropy satisfying `H(w|_{F_p}) = o(|F_p|)` simultaneously for
every admissible sparse digit-sum sequence `D` (and optionally with all ones supported on a
single random translate of `m ℤ^k` for any prescribed `m ≥ 1`). -/
theorem theorem_4_1 {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k) :
    Pk k ↔
      ∀ ν : Measure (BinField k),
        IsErgodicShift k ν →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        SupportedOnSublattice k m ν →
        ConvergesAE ν (simplexAvg k) := by
  constructor
  · intro hpk ν hν _ _ _
    exact (theorem_3_1_stationary hk).mp hpk ν hν.1
  · intro htest
    by_contra hfail
    obtain ⟨ν, herg, hzero, hsparse, hsub, hnotconv⟩ :=
      exists_sparse_binary_field_witness hk hm hmax hdec hfail
    exact hnotconv (htest ν herg hzero hsparse hsub)

end SimplexParity
end
