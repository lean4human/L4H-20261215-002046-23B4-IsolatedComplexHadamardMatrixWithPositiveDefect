import HallNicoaraIsolatedDefect.RowsThrough143

open scoped BigOperators Matrix

namespace HallNicoaraIsolatedDefect

private local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem minorModDeterminantNonzero : minorMod.det ≠ 0 := by
  have checked (i : Fin 143) :
      upperFactor i i ≠ 0 ∧
        ∀ j : Fin 143, (lowerFactor * upperFactor) i j = minorMod i j := by
    have hIndex : Fin.ofNat 143 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have h := factorRowsThrough143 i.val i.isLt
    unfold FactorRow at h
    simpa only [hIndex] using h
  have hProduct : lowerFactor * upperFactor = minorMod := by
    funext i j
    exact (checked i).2 j
  have hLowerTriangular : lowerFactor.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [lowerFactor, lowerResidue, if_neg (ne_of_lt hij), if_neg (not_lt_of_ge hij.le), Nat.cast_zero]
  have hUpperTriangular : upperFactor.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp only [upperFactor, upperResidue, if_neg (not_le_of_gt hij), Nat.cast_zero]
  have hLowerDet : lowerFactor.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular lowerFactor hLowerTriangular]
    simp [lowerFactor, lowerResidue]
  have hUpperDet : upperFactor.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hUpperTriangular]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (checked i).1)
  rw [← hProduct, Matrix.det_mul, hLowerDet, one_mul]
  exact hUpperDet

theorem minorDeterminantNonzero : minor.det ≠ 0 := by
  intro h
  apply minorModDeterminantNonzero
  change ((Int.castRingHom (ZMod 101)).mapMatrix minor).det = _
  rw [← RingHom.map_det, h, map_zero]

end HallNicoaraIsolatedDefect
