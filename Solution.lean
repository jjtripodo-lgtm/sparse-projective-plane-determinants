module

public import SparseDeterminantStatement
public import SparseComponent.TotalFamily.RealEntryTransfer
public import SparseComponent.TotalFamily.OrderObstruction

/-!
Proofs of the `Challenge` statements from the endpoints of the
`SparseComponent.TotalFamily` development.
-/

@[expose] public section

open Finset Matrix

namespace SparseDeterminant

theorem gamma_eq (r : ℝ) : gamma r = SparseComponent.gamma r := by
  unfold gamma SparseComponent.gamma SparseComponent.logGamma
  rfl

theorem slope_eq (r : ℝ) : slope r = SparseComponent.TotalFamily.slope r := by
  unfold slope SparseComponent.TotalFamily.slope
  rw [gamma_eq]

theorem rate_eq (r : ℝ) : rate r = SparseComponent.TotalFamily.rate r := by
  unfold rate SparseComponent.TotalFamily.rate SparseComponent.planeOrder
  ring

theorem slope_pos (r : ℝ) (hr : 2 < r) : 0 < slope r := by
  rw [slope_eq]
  exact SparseComponent.TotalFamily.slope_pos r hr

theorem det_le_all_count (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1) :
    |A.det| ≤
      Real.exp ((n : ℝ) * rate r + slope r * ((∑ i, ∑ j, A i j) - (r : ℝ) * (n : ℝ))) := by
  rw [rate_eq, slope_eq]
  exact SparseComponent.TotalFamily.determinant_real_total_family r hr3 hr14 n A hA

theorem det_le_budget (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r : ℝ) * (n : ℝ)) :
    |A.det| ≤
      ((r : ℝ) * ((r : ℝ) - 1) ^ (((r : ℝ) ^ 2 - r) / 2)) ^ ((n : ℝ) / ((r : ℝ) ^ 2 - r + 1)) :=
  SparseComponent.TotalFamily.literal_real_total_family r hr3 hr14 n A hA he

theorem det_lt_budget_of_not_dvd (r : ℕ) (hr3 : 3 ≤ r) (hr14 : r ≤ 14) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r : ℝ) * (n : ℝ))
    (hn : ¬ ((r : ℤ) ^ 2 - r + 1) ∣ (n : ℤ)) :
    |A.det| <
      ((r : ℝ) * ((r : ℝ) - 1) ^ (((r : ℝ) ^ 2 - r) / 2)) ^ ((n : ℝ) / ((r : ℝ) ^ 2 - r + 1)) := by
  have hB := SparseComponent.TotalFamily.binaryLift_binary A
  have hcast : (SparseComponent.TotalFamily.binaryLift A).map (fun x => (x : ℝ)) = A :=
    SparseComponent.TotalFamily.binaryLift_cast A hA
  have hc : ((∑ i, ∑ j, SparseComponent.TotalFamily.binaryLift A i j : ℤ) : ℝ) =
      ∑ i, ∑ j, A i j := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hcast
  have hsum : (∑ i, ∑ j, SparseComponent.TotalFamily.binaryLift A i j) ≤ (r : ℤ) * (n : ℤ) := by
    have h' : ((∑ i, ∑ j, SparseComponent.TotalFamily.binaryLift A i j : ℤ) : ℝ) ≤
        (((r : ℤ) * (n : ℤ) : ℤ) : ℝ) := by
      rw [hc]
      push_cast
      exact he
    exact_mod_cast h'
  have h := SparseComponent.TotalFamily.literal_total_family_strict_of_order_not_dvd
    r hr3 hr14 n (SparseComponent.TotalFamily.binaryLift A) hB hsum hn
  rwa [SparseComponent.TotalFamily.binaryLift_det A hA] at h

theorem bruhn_rautenbach (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ 3 * (n : ℝ)) :
    |A.det| ≤ (24 : ℝ) ^ ((n : ℝ) / 7) := by
  have h := det_le_budget 3 le_rfl (by norm_num) n A hA (by exact_mod_cast he)
  have h24 : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) ^ ((((3 : ℕ) : ℝ) ^ 2 - (3 : ℕ)) / 2) = 24 := by
    norm_num
  have h7 : (((3 : ℕ) : ℝ) ^ 2 - (3 : ℕ) + 1) = 7 := by norm_num
  rwa [h24, h7] at h

end SparseDeterminant
