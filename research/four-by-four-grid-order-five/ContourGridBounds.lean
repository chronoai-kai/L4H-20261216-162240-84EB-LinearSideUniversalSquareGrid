import Target
import Mathlib.Tactic

namespace ContourGridBounds

/-- The initial two endpoints are four units apart. Each insertion adds eight units. -/
def width (steps : ℕ) : ℤ := 4 + 8 * (steps : ℤ)

structure Within (steps : ℕ) (x y : ℤ) : Prop where
  x_nonneg : 0 ≤ x
  x_le : x ≤ width steps
  y_nonneg : 0 ≤ y
  height_le : 2 * y ≤ width steps

/-- For a contour point, the lower bound on x-y and upper bound on x+y
give the coordinate bounds. -/
theorem contour_within {steps : ℕ} {x y : ℤ} (height : 0 ≤ y)
    (left : 0 ≤ x - y) (right : x + y ≤ width steps) : Within steps x y := by
  exact ⟨by omega, by omega, height, by omega⟩

/-- A hidden point stays inside the larger rectangle. Once hidden, its
height is fixed and each later horizontal displacement is between zero and eight. -/
theorem hidden_stays_within {born final : ℕ} (bornEarlier : born ≤ final)
    {x y : ℤ} (initial : Within born x y) (shift : Fin (final - born) → ℤ)
    (steps : ∀ i, 0 ≤ shift i ∧ shift i ≤ 8) :
    Within final (x + ∑ i, shift i) y := by
  have shiftsNonnegative : 0 ≤ ∑ i, shift i :=
    Finset.sum_nonneg fun i _ => (steps i).1
  have shiftBound : (∑ i, shift i) ≤ 8 * ((final - born : ℕ) : ℤ) := by
    calc
      _ ≤ ∑ _ : Fin (final - born), (8 : ℤ) :=
        Finset.sum_le_sum fun i _ => (steps i).2
      _ = _ := by simp [mul_comm]
  have xLower := initial.x_nonneg
  have xUpper := initial.x_le
  have yUpper := initial.height_le
  unfold width at xUpper yUpper
  exact ⟨by omega, by unfold width; omega,
    initial.y_nonneg, by unfold width; omega⟩

/-- The integer coordinates become indices in the zero-based square grid. -/
theorem indices {steps : ℕ} {x y : ℤ} (bounded : Within steps x y) :
    ∃ i j : Fin (8 * (steps + 2)), (i.val : ℤ) = x ∧ (j.val : ℤ) = y := by
  have xLower := bounded.x_nonneg
  have yLower := bounded.y_nonneg
  have xUpper := bounded.x_le
  have yUpper := bounded.height_le
  unfold width at xUpper yUpper
  exact ⟨⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩,
    Int.toNat_of_nonneg xLower, Int.toNat_of_nonneg yLower⟩

/-- A final drawing built with the stated integer bounds uses points of
a square grid with eight times the order on each side. -/
theorem drawing_sites {n : ℕ} (order : 2 ≤ n) {p : Fin n → Pt45}
    (bounds : ∀ v, ∃ x y : ℤ, (p v) 0 = (x : ℝ) ∧ (p v) 1 = (y : ℝ) ∧
      Within (n - 2) x y) :
    ∀ v, ∃ i j : Fin (8 * n), (p v) 0 = (i.val : ℝ) ∧ (p v) 1 = (j.val : ℝ) := by
  intro v
  obtain ⟨x,y,hx,hy,h⟩ := bounds v
  obtain ⟨i,j,ex,ey⟩ := indices h
  have count : 8 * (n - 2 + 2) = 8 * n := by rw [Nat.sub_add_cancel order]
  refine ⟨Fin.cast count i, Fin.cast count j, ?_, ?_⟩
  · have he : (i.val : ℝ) = (x : ℝ) := by exact_mod_cast ex
    exact hx.trans he.symm
  · have he : (j.val : ℝ) = (y : ℝ) := by exact_mod_cast ey
    exact hy.trans he.symm

example : Within 1 6 2 := contour_within (by norm_num) (by norm_num) (by norm_num [width])

example : Within 3 18 2 := by
  have next := hidden_stays_within (born := 1) (final := 3) (x := 6) (y := 2)
      (by decide) (contour_within (by norm_num) (by norm_num) (by norm_num [width]))
      (![4,8] : Fin 2 → ℤ) (by intro i; fin_cases i <;> decide)
  simpa [Fin.sum_univ_two] using next

end ContourGridBounds

#print axioms ContourGridBounds.hidden_stays_within
#print axioms ContourGridBounds.drawing_sites
