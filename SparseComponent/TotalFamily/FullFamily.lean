module

public import SparseComponent.TotalFamily.Density3
public import SparseComponent.TotalFamily.Density7
public import SparseComponent.TotalFamily.Density8
public import SparseComponent.TotalFamily.Density9
public import SparseComponent.TotalFamily.Density10
public import SparseComponent.TotalFamily.Density11
public import SparseComponent.TotalFamily.Density12
public import SparseComponent.TotalFamily.Density13
public import SparseComponent.TotalFamily.Density14

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace SparseComponent.TotalFamily
open Finset Matrix Real TotalOnes

/-- Uniform unrestricted estimate for every density 3 through 14, using only binary entries. -/
theorem determinant_total_family (r : ℕ) (hr0 : 3 ≤ r) (hr1 : r ≤ 14)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) :
    |(A.det:ℝ)| ≤ exp (exponent r n (edgeCount A)) := by
  interval_cases r <;> norm_num only [Nat.cast_ofNat]
  · exact Density3.determinant_total_ones n A hA
  · exact Density4.determinant_total_ones n A hA
  · exact Density5.determinant_total_ones n A hA
  · exact Density6.determinant_total_ones n A hA
  · exact Density7.determinant_total_ones n A hA
  · exact Density8.determinant_total_ones n A hA
  · exact Density9.determinant_total_ones n A hA
  · exact Density10.determinant_total_ones n A hA
  · exact Density11.determinant_total_ones n A hA
  · exact Density12.determinant_total_ones n A hA
  · exact Density13.determinant_total_ones n A hA
  · exact Density14.determinant_total_ones n A hA

/-- Equality consists exactly of actual isolated projective-plane incidence components. -/
theorem determinant_total_family_equality_iff (r : ℕ) (hr0 : 3 ≤ r) (hr1 : r ≤ 14)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A) :
    |(A.det:ℝ)| = exp (exponent r n (edgeCount A)) ↔ ∀ i, PlaneRows A r (component A i) := by
  interval_cases r <;> norm_num only [Nat.cast_ofNat]
  · exact Density3.determinant_equality_iff n A hA
  · exact Density4.determinant_total_ones_equality_iff n A hA
  · exact Density5.determinant_total_ones_equality_iff n A hA
  · exact Density6.determinant_total_ones_equality_iff n A hA
  · exact Density7.determinant_equality_iff n A hA
  · exact Density8.determinant_equality_iff n A hA
  · exact Density9.determinant_equality_iff n A hA
  · exact Density10.determinant_equality_iff n A hA
  · exact Density11.determinant_equality_iff n A hA
  · exact Density12.determinant_equality_iff n A hA
  · exact Density13.determinant_equality_iff n A hA
  · exact Density14.determinant_equality_iff n A hA

/-- Total-budget form; no row or column degree cap is assumed. -/
theorem determinant_total_family_budget (r : ℕ) (hr0 : 3 ≤ r) (hr1 : r ≤ 14)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (he : edgeCount A ≤ (r:ℤ)*(n:ℤ)) :
    |(A.det:ℝ)| ≤ exp ((n:ℝ)*rate r) := by
  apply (determinant_total_family r hr0 hr1 n A hA).trans
  apply exp_le_exp.mpr
  have hrR : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
  have hb : (edgeCount A:ℝ)-(r:ℝ)*(n:ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr he
  have hm := mul_nonpos_of_nonneg_of_nonpos (slope_pos r hrR).le hb
  unfold exponent
  linarith

/-- Exact equality for a total budget, including the empty matrix. -/
theorem determinant_total_family_budget_equality_iff (r : ℕ) (hr0 : 3 ≤ r) (hr1 : r ≤ 14)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Binary A)
    (he : edgeCount A ≤ (r:ℤ)*(n:ℤ)) :
    |(A.det:ℝ)| = exp ((n:ℝ)*rate r) ↔ ∀ i, PlaneRows A r (component A i) := by
  constructor
  · intro heq
    have hup : exp (exponent r n (edgeCount A)) ≤ exp ((n:ℝ)*rate r) := by
      apply exp_le_exp.mpr
      have hrR : (2:ℝ) < r := by exact_mod_cast (show 2 < r by omega)
      have hb : (edgeCount A:ℝ)-(r:ℝ)*(n:ℝ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr he
      have hm := mul_nonpos_of_nonneg_of_nonpos (slope_pos r hrR).le hb
      unfold exponent
      linarith
    rw [← heq] at hup
    exact (determinant_total_family_equality_iff r hr0 hr1 n A hA).mp
      (le_antisymm (determinant_total_family r hr0 hr1 n A hA) hup)
  · intro hp
    have hd := all_plane_rowDegree A hA (r:ℤ) hp
    have hedge : edgeCount A = (r:ℤ)*(n:ℤ) := by simp [edgeCount, hd]; ring
    have h := (determinant_total_family_equality_iff r hr0 hr1 n A hA).mpr hp
    simpa [exponent, hedge] using h

/-- Source-entry endpoint with the explicit projective-plane determinant base. -/
theorem literal_total_family (r : ℕ) (hr0 : 3 ≤ r) (hr1 : r ≤ 14)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, A i j = 0 ∨ A i j = 1)
    (he : (∑ i, ∑ j, A i j) ≤ (r:ℤ)*(n:ℤ)) :
    |(A.det:ℝ)| ≤ ((r:ℝ)*((r:ℝ)-1)^(((r:ℝ)^2-r)/2))^((n:ℝ)/((r:ℝ)^2-r+1)) := by
  have h := determinant_total_family_budget r hr0 hr1 n A hA he
  rw [exp_rate_eq_design r n (by exact_mod_cast (show 2 ≤ r by omega))] at h
  simpa [designBlockDet, planeOrder] using h

#print axioms determinant_total_family
#print axioms determinant_total_family_equality_iff
#print axioms determinant_total_family_budget
#print axioms determinant_total_family_budget_equality_iff
#print axioms literal_total_family
end SparseComponent.TotalFamily
