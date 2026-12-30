-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Theorem41

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- Theorem 3.2 (`sim:thm:simplexentropy`), proved directly from Theorem 4.1:
given the one-map `L²` maximal inequality and `ℤ^k` ergodic decomposition, `P_k` (`k ≥ 1`) is
equivalent to almost sure convergence of the simplex averages under every ergodic stationary
binary field of zero full-lattice entropy. -/
theorem theorem_3_2 {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k) :
    Pk k ↔
      ∀ ν : Measure (BinField k),
        IsErgodicShift k ν →
        ZeroLatticeEntropy k ν →
        ConvergesAE ν (simplexAvg k) := by
  constructor
  · intro hpk ν hν _
    exact (theorem_3_1_stationary hk).mp hpk ν hν.1
  · intro htest
    exact (theorem_4_1 hk (m := 1) le_rfl hmax hdec).mpr (fun ν herg hzero _ _ => htest ν herg hzero)

end SimplexParity
end
