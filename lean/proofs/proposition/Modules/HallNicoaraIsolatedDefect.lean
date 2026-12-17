/- The analytic proof and the exact order-13 witness are adapted from
   D5/S3/Quantum/Tomography/MUB/HallNicoaraIsolatedDefect.lean in trureturing at
   df8a8689b652e29849428fe13f24bf6e06fe5f96. The determinant proof below
   uses a row-by-row LU certificate for the same minor modulo 101. -/
import Target
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! Hall and Nicoară’s order-thirteen example, arXiv:2611.20136v2, Theorem 1.1.
The witness and tangent use equations (4.1) and (4.2). The isolation proof
takes a limit of normalized chords and verifies a linear combination of the
row equations that survives at second order. -/

open scoped BigOperators Matrix

namespace HallNicoaraIsolatedDefect

private def IsDephased {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  (∀ i j, Complex.normSq (H i j) = 1) ∧
  (∀ i j,
    Finset.univ.sum (fun k : Fin (n + 1) => H i k * star (H j k)) =
      (if i = j then (n : ℂ) + 1 else 0)) ∧
  (∀ j, H 0 j = 1) ∧
  (∀ i, H i 0 = 1)

private def HasPositiveDefect {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ R : Fin (n + 1) → Fin (n + 1) → ℝ,
    (∃ i j, R i j ≠ 0) ∧
    (∀ j, R 0 j = 0) ∧
    (∀ i, R i 0 = 0) ∧
    ∀ i j, i < j →
      Finset.univ.sum (fun k : Fin (n + 1) =>
        H i k * star (H j k) * ((R i k : ℂ) - (R j k : ℂ))) = 0

private def IsIsolated {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ K : Fin (n + 1) → Fin (n + 1) → ℂ,
      IsDephased K →
      (∀ i j, Complex.normSq (K i j - H i j) < ε) →
      K = H

def claim : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Fin (n + 1) → ℂ),
    IsDephased H ∧
    HasPositiveDefect H ∧
    IsIsolated H

open Filter Topology

namespace HadamardIsolation

variable {n : ℕ}

private abbrev Mat (n : ℕ) := Fin (n+1) → Fin (n+1) → ℂ

/-- Normalize the entrywise chords of a sequence of distinct nearby matrices.
This uses compactness and makes no regularity assumption on the approach. -/
private theorem approachFromNonisolated (H : Mat n) (hH : IsDephased H)
    (nonisolated : ¬ IsIsolated H) :
    ∃ (K : ℕ → Mat n) (t : ℕ → ℝ) (z : ℕ → Mat n) (lim : Mat n),
      (∀ m, IsDephased (K m)) ∧
      (∀ m, 0 < t m) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 lim) ∧ ‖lim‖ = 1 ∧
      (∀ m i j, K m i j = H i j * (1 + (t m : ℂ) * z m i j)) ∧
      (∀ m j, z m 0 j = 0) ∧ (∀ m i, z m i 0 = 0) := by
  classical
  have nearby (m : ℕ) : ∃ K : Mat n, IsDephased K ∧ K ≠ H ∧
      ∀ i j, Complex.normSq (K i j - H i j) < (1 / ((m : ℝ) + 1)) ^ 2 := by
    have h := nonisolated
    unfold IsIsolated at h
    push Not at h
    obtain ⟨K, hK, close, ne⟩ := h ((1 / ((m : ℝ) + 1)) ^ 2) (by positivity)
    exact ⟨K, hK, ne, close⟩
  choose K hK hne hclose using nearby
  let chord (m : ℕ) : Mat n := fun i j => (K m i j - H i j) * star (H i j)
  have norm_H (i j) : ‖H i j‖ = 1 := by
    have hi := hH.1 i j
    rw [← Complex.sq_norm] at hi
    nlinarith [norm_nonneg (H i j)]
  have unit_H (i j) : H i j * star (H i j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hH.1 i j, Complex.ofReal_one]
  have chord_eq (m i j) : H i j * chord m i j = K m i j - H i j := by
    unfold chord
    calc
      _ = (H i j * star (H i j)) * (K m i j - H i j) := by ring
      _ = _ := by rw [unit_H, one_mul]
  let t (m : ℕ) : ℝ := ‖chord m‖
  have tpos m : 0 < t m := by
    refine norm_pos_iff.mpr ?_
    intro hz
    apply hne m
    funext i j
    apply sub_eq_zero.mp
    rw [← chord_eq, hz]
    simp
  have t_bound m : t m ≤ 1 / ((m : ℝ) + 1) := by
    have rhs_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hpointwise (i j) : ‖chord m i j‖ ≤ 1 / ((m : ℝ) + 1) := by
      have close := hclose m i j
      rw [← Complex.sq_norm] at close
      have bound : ‖K m i j - H i j‖ ≤ 1 / ((m : ℝ) + 1) := by
        nlinarith [norm_nonneg (K m i j - H i j)]
      simpa [chord, norm_mul, norm_star, norm_H] using bound
    exact (pi_norm_le_iff_of_nonneg rhs_pos.le).2 fun i =>
      (pi_norm_le_iff_of_nonneg rhs_pos.le).2 (hpointwise i)
  have tzero : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun m => (tpos m).le) t_bound tendsto_one_div_add_atTop_nhds_zero_nat
  let z (m : ℕ) : Mat n := (t m)⁻¹ • chord m
  have zunit m : ‖z m‖ = 1 := by
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (tpos m)]
    change (t m)⁻¹ * t m = 1
    exact inv_mul_cancel₀ (tpos m).ne'
  obtain ⟨lim, hlim, subseq, increasing, hz⟩ :=
    (isCompact_sphere (0 : Mat n) 1).tendsto_subseq
      (x := z) (fun m => by simpa [Metric.mem_sphere, dist_zero_right] using zunit m)
  refine ⟨K ∘ subseq, t ∘ subseq, z ∘ subseq, lim, fun m => hK _, fun m => tpos _,
    tzero.comp increasing.tendsto_atTop, hz, ?_, ?_, ?_, ?_⟩
  · simpa [Metric.mem_sphere, dist_zero_right] using hlim
  · intro m i j
    let k := subseq m
    change K k i j = H i j * (1 + (t k : ℂ) * z k i j)
    have recover : (t k : ℂ) * z k i j = chord k i j := by
      change (t k : ℂ) * ((((t k)⁻¹ : ℝ) : ℂ) * chord k i j) = _
      rw [← mul_assoc]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (tpos k).ne', Complex.ofReal_one, one_mul]
    rw [recover, mul_add, mul_one, chord_eq]
    ring
  · intro m j
    change ((t (subseq m))⁻¹ : ℝ) • chord (subseq m) 0 j = 0
    simp [chord, (hK (subseq m)).2.2.1, hH.2.2.1]
  · intro m i
    change ((t (subseq m))⁻¹ : ℝ) • chord (subseq m) i 0 = 0
    simp [chord, (hK (subseq m)).2.2.2, hH.2.2.2]

private abbrev RealMat (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ

private def firstOrder (H : Mat n) (R : RealMat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) * ((R i k : ℂ) - (R j k : ℂ))

private def secondOrder (H : Mat n) (R : RealMat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) * (((R i k - R j k)^2 : ℝ) : ℂ)

private noncomputable def remainder (H z : Mat n) : Mat n :=
  fun i j => ∑ k, H i k * star (H j k) *
    (z i k * star (z j k) - (((Complex.normSq (z i k) + Complex.normSq (z j k))/2 : ℝ) : ℂ))

private theorem entryEquation {h k z : ℂ} {t : ℝ} (tpos : 0 < t)
    (hnorm : Complex.normSq h = 1) (knorm : Complex.normSq k = 1)
    (relation : k = h * (1 + (t : ℂ) * z)) :
    2 * z.re + t * Complex.normSq z = 0 := by
  rw [relation, Complex.normSq_mul, hnorm, one_mul] at knorm
  have expand : Complex.normSq (1 + (t : ℂ) * z) =
      1 + t * (2 * z.re + t * Complex.normSq z) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [expand] at knorm
  have zeroProduct : t * (2 * z.re + t * Complex.normSq z) = 0 := by linarith
  exact (mul_eq_zero.mp zeroProduct).resolve_left tpos.ne'

private theorem conjugateChord (t : ℝ) (z : ℂ) :
    star (1 + (t : ℂ) * z) = 1 + (t : ℂ) * star z := by
  simp [star_add, star_mul, Complex.conj_ofReal, mul_comm]

private theorem rawRowEquation (H K z : Mat n) (t : ℝ) (tpos : 0 < t)
    (hH : IsDephased H) (hK : IsDephased K)
    (relation : ∀ i j, K i j = H i j * (1 + (t : ℂ) * z i j)) (i j : Fin (n+1)) :
    (∑ k, H i k * star (H j k) *
      (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) = 0 := by
  have scalar (k : Fin (n+1)) :
      K i k * star (K j k) =
        H i k * star (H j k) + (t : ℂ) *
          (H i k * star (H j k) *
            (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) := by
    rw [relation i k, relation j k, star_mul, conjugateChord]
    ring
  have he := hK.2.1 i j
  simp_rw [scalar] at he
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hH.2.1 i j] at he
  have prod : (t : ℂ) * (∑ k, H i k * star (H j k) *
      (z i k + star (z j k) + (t : ℂ) * (z i k * star (z j k)))) = 0 := by
    linear_combination he
  exact (mul_eq_zero.mp prod).resolve_left (by exact_mod_cast tpos.ne')

private theorem phaseDecomposition {a b : ℂ} {t : ℝ}
    (ha : 2 * a.re + t * Complex.normSq a = 0)
    (hb : 2 * b.re + t * Complex.normSq b = 0) :
    a + star b =
      Complex.I * ((a.im : ℂ) - (b.im : ℂ)) -
        (t : ℂ) * (((Complex.normSq a + Complex.normSq b) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im] <;>
    linarith only [ha,hb]

private theorem chordConstraint (H K z : Mat n) (t : ℝ) (tpos : 0 < t)
    (hH : IsDephased H) (hK : IsDephased K)
    (relation : ∀ i j, K i j = H i j * (1 + (t : ℂ) * z i j)) (i j : Fin (n+1)) :
    Complex.I * firstOrder H (fun r c => (z r c).im) i j +
      (t : ℂ) * remainder H z i j = 0 := by
  have entry (r c : Fin (n+1)) := entryEquation tpos (hH.1 r c) (hK.1 r c) (relation r c)
  rw [firstOrder, remainder, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have row := rawRowEquation H K z t tpos hH hK relation i j
  convert row using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [phaseDecomposition (entry i k) (entry j k)]
  ring

private theorem remainderImaginary (H : Mat n) (R : RealMat n) :
    remainder H (fun i k => (R i k : ℂ) * Complex.I) =
      (-1/2 : ℝ) • secondOrder H R := by
  have coefficient (a b : ℝ) :
      ((a : ℂ) * Complex.I) * star ((b : ℂ) * Complex.I) -
          (((Complex.normSq ((a : ℂ) * Complex.I) +
             Complex.normSq ((b : ℂ) * Complex.I)) / 2 : ℝ) : ℂ) =
        (-1/2 : ℂ) * (((a-b)^2 : ℝ) : ℂ) := by
    have halfCast : ((-1/2 : ℝ) : ℂ) = (-1/2 : ℂ) := by norm_num
    rw [← halfCast, ← Complex.ofReal_mul]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re]
      ring
    · rw [Complex.ofReal_im]
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_im]
  funext i j
  simp only [remainder, secondOrder, Pi.smul_apply, Complex.real_smul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coefficient]
  push_cast
  ring

/-- A real linear combination that kills the first variation must also kill
the quadratic variation on at least one nonzero tangent of a non-isolated point. -/
private theorem tangentWithVanishingObstruction (H : Mat n) (hH : IsDephased H)
    (nonisolated : ¬ IsIsolated H) (weight : Mat n →L[ℝ] ℝ)
    (kills : ∀ R : RealMat n, (∀ k, R 0 k = 0) → (∀ r, R r 0 = 0) →
      weight (fun i j => Complex.I * firstOrder H R i j) = 0) :
    ∃ R : RealMat n, R ≠ 0 ∧ (∀ k, R 0 k = 0) ∧ (∀ r, R r 0 = 0) ∧
      firstOrder H R = 0 ∧ weight (secondOrder H R) = 0 := by
  obtain ⟨K, t, z, lim, hK, tpos, ht, hz, hn, recover, zrow, zcol⟩ :=
    approachFromNonisolated H hH nonisolated
  let R : RealMat n := fun i j => (lim i j).im
  have pairLimit : Tendsto (fun m => (t m, z m)) atTop (𝓝 (0, lim)) := ht.prodMk_nhds hz
  have limReal (i j : Fin (n+1)) : (lim i j).re = 0 := by
    let f (p : ℝ × Mat n) : ℝ := 2 * (p.2 i j).re + p.1 * Complex.normSq (p.2 i j)
    have fcont : Continuous f := by unfold f; fun_prop
    have hl := fcont.continuousAt.tendsto.comp pairLimit
    have hseq : (fun m => f (t m, z m)) = fun _ : ℕ => 0 := by
      funext m
      exact entryEquation (tpos m) (hH.1 i j) ((hK m).1 i j) (recover m i j)
    change Tendsto (fun m => f (t m, z m)) atTop (𝓝 (f (0, lim))) at hl
    rw [hseq] at hl
    have heq := tendsto_nhds_unique hl tendsto_const_nhds
    dsimp [f] at heq
    linarith
  have limComplex : lim = fun i j => (R i j : ℂ) * Complex.I := by
    funext i j
    apply Complex.ext <;>
      simp [R, limReal, Complex.mul_re, Complex.mul_im]
  have Rne : R ≠ 0 := by
    intro h
    have zeroLim : lim = 0 := by
      rw [limComplex, h]
      funext i j
      simp
    simp [zeroLim] at hn
  have limitEntry (i j : Fin (n+1)) :
      Tendsto (fun m => z m i j) atTop (𝓝 (lim i j)) := by
    have hcont : Continuous (fun M : Mat n => M i j) := by fun_prop
    exact hcont.continuousAt.tendsto.comp hz
  have Rrow j : R 0 j = 0 := by
    have hc := limitEntry 0 j
    simp only [zrow] at hc
    have e := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0 : ℂ)))
    simp [R,e]
  have Rcol i : R i 0 = 0 := by
    have hc := limitEntry i 0
    simp only [zcol] at hc
    have e := tendsto_nhds_unique hc (tendsto_const_nhds (x := (0 : ℂ)))
    simp [R,e]
  let phases (M : Mat n) : RealMat n := fun i j => (M i j).im
  let linear (M : Mat n) : Mat n := fun i j => Complex.I * firstOrder H (phases M) i j
  have hrow (m : ℕ) : linear (z m) + t m • remainder H (z m) = 0 := by
    funext i j
    simp only [linear, phases, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Pi.zero_apply]
    exact chordConstraint H (K m) (z m) (t m) (tpos m) hH (hK m) (recover m) i j
  have continuation : Continuous (fun p : ℝ × Mat n =>
      linear p.2 + p.1 • remainder H p.2) := by
    unfold linear phases firstOrder remainder
    fun_prop
  have linearZero : linear lim = 0 := by
    have hf := continuation.continuousAt.tendsto.comp pairLimit
    change Tendsto (fun m => linear (z m) + t m • remainder H (z m)) atTop
      (𝓝 (linear lim + (0 : ℝ) • remainder H lim)) at hf
    simp only [hrow] at hf
    simpa using tendsto_nhds_unique hf tendsto_const_nhds
  have tangentZero : firstOrder H R = 0 := by
    funext i j
    have eq := congrFun (congrFun linearZero i) j
    exact (mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero
  have remainderZero m : weight (remainder H (z m)) = 0 := by
    have hc := congrArg weight (hrow m)
    have killed : weight (linear (z m)) = 0 := by
      exact kills (phases (z m)) (fun j => by simp [phases, zrow])
        (fun i => by simp [phases, zcol])
    simp only [map_add, map_smul, map_zero, killed, zero_add, smul_eq_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_left (tpos m).ne'
  have remainderCont : Continuous (fun M => weight (remainder H M)) := by
    unfold remainder
    fun_prop
  have remLim : weight (remainder H lim) = 0 := by
    have h := remainderCont.continuousAt.tendsto.comp hz
    change Tendsto (fun m => weight (remainder H (z m))) atTop
      (𝓝 (weight (remainder H lim))) at h
    simp only [remainderZero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  rw [limComplex, remainderImaginary, map_smul, smul_eq_mul] at remLim
  have obstruction := (mul_eq_zero.mp remLim).resolve_left (by norm_num)
  exact ⟨R,Rne,Rrow,Rcol,tangentZero,obstruction⟩

end HadamardIsolation

open HadamardIsolation

/-- Exponent matrix from Hall and Nicoară, arXiv:2611.20136v2, equation (4.1). -/
private def exponentMatrix : Fin 13 → Fin 13 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 2, 2, 2, 3, 3, 4, 4, 4],
    ![0, 0, 0, 1, 3, 4, 4, 5, 1, 4, 2, 2, 3],
    ![0, 0, 2, 4, 4, 1, 3, 4, 3, 0, 1, 5, 2],
    ![0, 0, 3, 3, 2, 0, 2, 5, 5, 2, 4, 2, 5],
    ![0, 2, 3, 0, 3, 5, 0, 3, 1, 2, 5, 5, 3],
    ![0, 2, 5, 3, 5, 4, 2, 2, 5, 0, 0, 2, 3],
    ![0, 2, 5, 4, 1, 0, 5, 3, 3, 4, 3, 1, 1],
    ![0, 3, 1, 3, 5, 3, 1, 5, 0, 3, 3, 5, 1],
    ![0, 3, 4, 0, 2, 4, 2, 0, 3, 0, 2, 4, 0],
    ![0, 4, 1, 4, 3, 3, 5, 1, 3, 2, 0, 1, 5],
    ![0, 4, 3, 1, 5, 2, 4, 3, 1, 0, 4, 2, 0],
    ![0, 4, 3, 2, 1, 1, 5, 1, 5, 4, 1, 4, 3]]

/-- Integral dephased tangent from Hall and Nicoară, equation (4.2). -/
private def tangent : Fin 13 → Fin 13 → ℤ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -2, -1, -1, -1, 2, -4, -1, -4, 2, 2, -4, -1],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, 1, 4, 1, 1, -2, 1, -4, -1, 1, -2, 1],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, -2, -2, -2, -4, -1, -2, -2, -2],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, 1, -5, -2, -4, -1, 1, -5, -2],
    ![0, -4, -4, -4, -4, -4, -4, -4, -8, -4, -4, -4, -4],
    ![0, 2, -1, -1, -1, 2, -4, -1, -4, -2, 2, -4, -1],
    ![0, -1, -2, -2, -2, 1, -5, -2, -4, -1, 1, -5, -2],
    ![0, -1, -2, 1, -2, 1, -2, -2, -4, -1, 1, -2, -2],
    ![0, -1, -2, -2, -2, -2, -2, -2, -4, -1, -2, -2, -2]]

private abbrev Eisenstein := QuadraticAlgebra ℤ (-1) 1

private local instance : DecidableEq Eisenstein := fun x y =>
  decidable_of_iff (x.re = y.re ∧ x.im = y.im)
    ⟨fun h => QuadraticAlgebra.ext h.1 h.2,
      fun h => ⟨congrArg QuadraticAlgebra.re h, congrArg QuadraticAlgebra.im h⟩⟩

private def omega : Eisenstein := ⟨0, 1⟩

private def exactMatrix (i j : Fin 13) : Eisenstein :=
  omega ^ exponentMatrix i j

private def UnitEntryRow (i : Fin 13) : Prop :=
  ∀ j : Fin 13, exactMatrix i j * star (exactMatrix i j) = 1

private theorem unitEntryRow00 : UnitEntryRow 0 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow01 : UnitEntryRow 1 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow02 : UnitEntryRow 2 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow03 : UnitEntryRow 3 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow04 : UnitEntryRow 4 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow05 : UnitEntryRow 5 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow06 : UnitEntryRow 6 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow07 : UnitEntryRow 7 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow08 : UnitEntryRow 8 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow09 : UnitEntryRow 9 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow10 : UnitEntryRow 10 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow11 : UnitEntryRow 11 := by
  unfold UnitEntryRow
  decide +kernel
private theorem unitEntryRow12 : UnitEntryRow 12 := by
  unfold UnitEntryRow
  decide +kernel

private theorem unitEntry : ∀ i : Fin 13, UnitEntryRow i := by
  intro i
  fin_cases i
  · exact unitEntryRow00
  · exact unitEntryRow01
  · exact unitEntryRow02
  · exact unitEntryRow03
  · exact unitEntryRow04
  · exact unitEntryRow05
  · exact unitEntryRow06
  · exact unitEntryRow07
  · exact unitEntryRow08
  · exact unitEntryRow09
  · exact unitEntryRow10
  · exact unitEntryRow11
  · exact unitEntryRow12

private def RowGramRow (i : Fin 13) : Prop :=
  ∀ j : Fin 13, (∑ k : Fin 13, exactMatrix i k * star (exactMatrix j k)) =
    if i = j then (13 : Eisenstein) else 0

private theorem rowGramRow00 : RowGramRow 0 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow01 : RowGramRow 1 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow02 : RowGramRow 2 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow03 : RowGramRow 3 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow04 : RowGramRow 4 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow05 : RowGramRow 5 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow06 : RowGramRow 6 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow07 : RowGramRow 7 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow08 : RowGramRow 8 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow09 : RowGramRow 9 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow10 : RowGramRow 10 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow11 : RowGramRow 11 := by
  unfold RowGramRow
  decide +kernel
private theorem rowGramRow12 : RowGramRow 12 := by
  unfold RowGramRow
  decide +kernel

private theorem rowGram : ∀ i : Fin 13, RowGramRow i := by
  intro i
  fin_cases i
  · exact rowGramRow00
  · exact rowGramRow01
  · exact rowGramRow02
  · exact rowGramRow03
  · exact rowGramRow04
  · exact rowGramRow05
  · exact rowGramRow06
  · exact rowGramRow07
  · exact rowGramRow08
  · exact rowGramRow09
  · exact rowGramRow10
  · exact rowGramRow11
  · exact rowGramRow12

private theorem dephasedExact :
    (∀ j : Fin 13, exactMatrix 0 j = 1) ∧ (∀ i : Fin 13, exactMatrix i 0 = 1) := by decide

private theorem dephasedTangent :
    (∀ j : Fin 13, tangent 0 j = 0) ∧ (∀ i : Fin 13, tangent i 0 = 0) := by decide

private def TangentIdentityRow (i : Fin 13) : Prop :=
  ∀ j : Fin 13, (∑ k : Fin 13, exactMatrix i k * star (exactMatrix j k) *
    ((tangent i k : Eisenstein) - (tangent j k : Eisenstein))) = 0

private theorem tangentIdentitiesRow00 : TangentIdentityRow 0 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow01 : TangentIdentityRow 1 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow02 : TangentIdentityRow 2 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow03 : TangentIdentityRow 3 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow04 : TangentIdentityRow 4 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow05 : TangentIdentityRow 5 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow06 : TangentIdentityRow 6 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow07 : TangentIdentityRow 7 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow08 : TangentIdentityRow 8 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow09 : TangentIdentityRow 9 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow10 : TangentIdentityRow 10 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow11 : TangentIdentityRow 11 := by
  unfold TangentIdentityRow
  decide +kernel
private theorem tangentIdentitiesRow12 : TangentIdentityRow 12 := by
  unfold TangentIdentityRow
  decide +kernel

private theorem tangentIdentities : ∀ i : Fin 13, TangentIdentityRow i := by
  intro i
  fin_cases i
  · exact tangentIdentitiesRow00
  · exact tangentIdentitiesRow01
  · exact tangentIdentitiesRow02
  · exact tangentIdentitiesRow03
  · exact tangentIdentitiesRow04
  · exact tangentIdentitiesRow05
  · exact tangentIdentitiesRow06
  · exact tangentIdentitiesRow07
  · exact tangentIdentitiesRow08
  · exact tangentIdentitiesRow09
  · exact tangentIdentitiesRow10
  · exact tangentIdentitiesRow11
  · exact tangentIdentitiesRow12

private noncomputable def complexOmega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private theorem complexOmegaSquare : complexOmega * complexOmega = -1 + complexOmega := by
  apply Complex.ext <;> norm_num [complexOmega, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im]
  · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · ring

private noncomputable def embedding : Eisenstein →+* ℂ :=
  (QuadraticAlgebra.lift
    (a := (-1 : ℤ)) (b := (1 : ℤ))
    ⟨complexOmega, by simpa using complexOmegaSquare⟩).toRingHom

private theorem embedding_apply (z : Eisenstein) :
    embedding z = (z.re : ℂ) + (z.im : ℂ) * complexOmega := by
  simp [embedding, QuadraticAlgebra.lift, zsmul_eq_mul]

private theorem embedding_star (z : Eisenstein) : embedding (star z) = star (embedding z) := by
  rw [embedding_apply, embedding_apply, QuadraticAlgebra.star_mk]
  apply Complex.ext <;>
    simp [complexOmega, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

private noncomputable def matrix (i j : Fin 13) : ℂ :=
  embedding (exactMatrix i j)

private theorem matrixDephased : IsDephased (n := 12) matrix := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h := congrArg embedding (unitEntry i j)
    rw [map_mul, map_one, embedding_star, Complex.star_def, Complex.mul_conj] at h
    simpa [matrix] using congrArg Complex.re h
  · intro i j
    have h := congrArg embedding (rowGram i j)
    rw [map_sum] at h
    simp_rw [map_mul, embedding_star] at h
    by_cases eq : i = j <;>
      simpa [eq, matrix, map_ofNat, show (12 : ℂ) + 1 = 13 by norm_num] using h
  · intro j
    simp [matrix, dephasedExact.1]
  · intro i
    simp [matrix, dephasedExact.2]

private theorem positiveDefect : HasPositiveDefect (n := 12) matrix := by
  refine ⟨fun i j => (tangent i j : ℝ), ⟨1, 1, ?_⟩, ?_, ?_, ?_⟩
  · have h : tangent 1 1 = -2 := by decide
    norm_num [h]
  · intro j
    simp [dephasedTangent.1]
  · intro i
    simp [dephasedTangent.2]
  · intro i j _
    have h := congrArg embedding (tangentIdentities i j)
    rw [map_sum, map_zero] at h
    simpa [matrix, embedding_star] using h

/-- Integer coefficients of the real linear combination of row equations. -/
private def exactWeight : Fin 13 → Fin 13 → Eisenstein :=
  ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨12, 0⟩, ⟨30, -18⟩, ⟨12, -6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, -6⟩, ⟨6, -6⟩, ⟨0, 18⟩, ⟨6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, -6⟩, ⟨6, 12⟩, ⟨0, 0⟩, ⟨6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, 0⟩, ⟨-6, -12⟩, ⟨0, 12⟩, ⟨0, -12⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨-4, 0⟩, ⟨-8, 0⟩, ⟨-6, 6⟩, ⟨-12, 0⟩, ⟨0, -6⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨-6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨8, 0⟩, ⟨22, 0⟩, ⟨-12, -6⟩, ⟨12, 18⟩, ⟨18, -12⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨-6, -12⟩, ⟨-8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨6, 0⟩, ⟨-18, 12⟩, ⟨12, -12⟩, ⟨0, -12⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨24, 0⟩, ⟨-6, 0⟩, ⟨-6, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 6⟩, ⟨-18, 6⟩, ⟨0, 0⟩, ⟨6, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨18, -18⟩, ⟨0, 12⟩, ⟨0, -6⟩, ⟨0, 6⟩, ⟨12, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩],
    ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]]

private def exactWeightedEntry (i j k : Fin 13) : Eisenstein :=
  exactWeight i j * (exactMatrix i k * star (exactMatrix j k))

private def exactLinearCoefficient (r k : Fin 13) : Eisenstein :=
  (∑ j : Fin 13, exactWeightedEntry r j k) -
    ∑ i : Fin 13, exactWeightedEntry i r k

private def ZeroImaginaryRow (r : Fin 13) : Prop :=
  ∀ k : Fin 13, r ≠ 0 → k ≠ 0 → (exactLinearCoefficient r k).im = 0

private theorem zeroImaginaryCoefficientRow00 : ZeroImaginaryRow 0 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow01 : ZeroImaginaryRow 1 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow02 : ZeroImaginaryRow 2 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow03 : ZeroImaginaryRow 3 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow04 : ZeroImaginaryRow 4 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow05 : ZeroImaginaryRow 5 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow06 : ZeroImaginaryRow 6 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow07 : ZeroImaginaryRow 7 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow08 : ZeroImaginaryRow 8 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow09 : ZeroImaginaryRow 9 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow10 : ZeroImaginaryRow 10 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow11 : ZeroImaginaryRow 11 := by
  unfold ZeroImaginaryRow
  decide +kernel
private theorem zeroImaginaryCoefficientRow12 : ZeroImaginaryRow 12 := by
  unfold ZeroImaginaryRow
  decide +kernel

private theorem zeroImaginaryCoefficient : ∀ i : Fin 13, ZeroImaginaryRow i := by
  intro i
  fin_cases i
  · exact zeroImaginaryCoefficientRow00
  · exact zeroImaginaryCoefficientRow01
  · exact zeroImaginaryCoefficientRow02
  · exact zeroImaginaryCoefficientRow03
  · exact zeroImaginaryCoefficientRow04
  · exact zeroImaginaryCoefficientRow05
  · exact zeroImaginaryCoefficientRow06
  · exact zeroImaginaryCoefficientRow07
  · exact zeroImaginaryCoefficientRow08
  · exact zeroImaginaryCoefficientRow09
  · exact zeroImaginaryCoefficientRow10
  · exact zeroImaginaryCoefficientRow11
  · exact zeroImaginaryCoefficientRow12

private def exactQuadraticRow (i : Fin 13) : Eisenstein :=
  ∑ j : Fin 13, ∑ k : Fin 13,
    exactWeightedEntry i j k * (((tangent i k - tangent j k)^2 : ℤ) : Eisenstein)

private def exactWeightedQuadratic : Eisenstein :=
  ∑ i : Fin 13, exactQuadraticRow i

private theorem sumFin13 {M : Type*} [AddCommMonoid M] (f : Fin 13 → M) :
    (∑ i, f i) =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 +
        (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]

private theorem exactQuadraticRow00 : exactQuadraticRow 0 = ⟨0, 0⟩ := by decide +kernel
private theorem exactQuadraticRow01 : exactQuadraticRow 1 = ⟨-272, 0⟩ := by decide +kernel
private theorem exactQuadraticRow02 : exactQuadraticRow 2 = ⟨-144, 96⟩ := by decide +kernel
private theorem exactQuadraticRow03 : exactQuadraticRow 3 = ⟨-996, -144⟩ := by decide +kernel
private theorem exactQuadraticRow04 : exactQuadraticRow 4 = ⟨-48, -96⟩ := by decide +kernel
private theorem exactQuadraticRow05 : exactQuadraticRow 5 = ⟨0, 0⟩ := by decide +kernel
private theorem exactQuadraticRow06 : exactQuadraticRow 6 = ⟨-24, -216⟩ := by decide +kernel
private theorem exactQuadraticRow07 : exactQuadraticRow 7 = ⟨156, -336⟩ := by decide +kernel
private theorem exactQuadraticRow08 : exactQuadraticRow 8 = ⟨-880, 168⟩ := by decide +kernel
private theorem exactQuadraticRow09 : exactQuadraticRow 9 = ⟨-2040, 144⟩ := by decide +kernel
private theorem exactQuadraticRow10 : exactQuadraticRow 10 = ⟨192, -216⟩ := by decide +kernel
private theorem exactQuadraticRow11 : exactQuadraticRow 11 = ⟨24, -72⟩ := by decide +kernel
private theorem exactQuadraticRow12 : exactQuadraticRow 12 = ⟨0, 0⟩ := by decide +kernel

private theorem exactQuadraticCoefficient :
    2 * exactWeightedQuadratic.re + exactWeightedQuadratic.im = -8736 := by
  rw [exactWeightedQuadratic, sumFin13, exactQuadraticRow00, exactQuadraticRow01,
    exactQuadraticRow02, exactQuadraticRow03, exactQuadraticRow04, exactQuadraticRow05,
    exactQuadraticRow06, exactQuadraticRow07, exactQuadraticRow08, exactQuadraticRow09,
    exactQuadraticRow10, exactQuadraticRow11, exactQuadraticRow12] <;>
  decide +kernel

private noncomputable def weightedSum (Z : Mat 12) : ℂ :=
  ∑ i : Fin 13, ∑ j : Fin 13, embedding (exactWeight i j) * Z i j

private noncomputable def witnessWeight : Mat 12 →L[ℝ] ℝ where
  toFun Z := (weightedSum Z).re
  map_add' X Y := by
    simp [weightedSum, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
  map_smul' t Z := by
    change (weightedSum (t • Z)).re = t * (weightedSum Z).re
    have factored : weightedSum (t • Z) = (t : ℂ) * weightedSum Z := by
      simp only [weightedSum, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [factored]
    simp [Complex.mul_re]
  cont := by unfold weightedSum; fun_prop

private theorem weightOnSecondOrder :
    witnessWeight (secondOrder matrix (fun i j => (tangent i j : ℝ))) = -4368 := by
  change (weightedSum (secondOrder matrix (fun i j => (tangent i j : ℝ)))).re = _
  have exactValue :
      weightedSum (secondOrder matrix (fun i j => (tangent i j : ℝ))) =
        embedding exactWeightedQuadratic := by
    simp only [weightedSum, secondOrder, exactWeightedQuadratic, exactQuadraticRow, exactWeightedEntry, matrix,
      map_sum, map_mul, map_sub, map_pow, embedding_star, map_intCast, Int.cast_pow, Int.cast_sub,
      Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_intCast, Finset.mul_sum, mul_assoc]
  rw [exactValue, embedding_apply]
  simp [complexOmega, Complex.add_re, Complex.mul_re]
  have h : (2 : ℝ) * (exactWeightedQuadratic.re : ℝ) +
      (exactWeightedQuadratic.im : ℝ) = -8736 := by
    exact_mod_cast exactQuadraticCoefficient
  linarith

private theorem exchangeRowSums (R : RealMat 12) (c : Fin 13 → Fin 13 → Fin 13 → ℂ) :
    (∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13, c i j k * ((R i k : ℂ) - R j k)) =
      ∑ r : Fin 13, ∑ k : Fin 13,
        ((∑ j : Fin 13, c r j k * (R r k : ℂ)) -
          ∑ i : Fin 13, c i r k * (R r k : ℂ)) := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have forward :
      (∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13, c i j k * (R i k : ℂ)) =
        ∑ i : Fin 13, ∑ k : Fin 13, ∑ j : Fin 13, c i j k * (R i k : ℂ) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have backward :
      (∑ i : Fin 13, ∑ j : Fin 13, ∑ k : Fin 13, c i j k * (R j k : ℂ)) =
        ∑ j : Fin 13, ∑ k : Fin 13, ∑ i : Fin 13, c i j k * (R j k : ℂ) := by
    calc
      _ = ∑ j : Fin 13, ∑ i : Fin 13, ∑ k : Fin 13, c i j k * (R j k : ℂ) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  exact congrArg₂ (· - ·) forward backward

private theorem firstOrderExchange (R : RealMat 12) :
    weightedSum (firstOrder matrix R) =
      ∑ r : Fin 13, ∑ k : Fin 13, embedding (exactLinearCoefficient r k) * (R r k : ℂ) := by
  let c (i j k : Fin 13) := embedding (exactWeightedEntry i j k)
  have hLeft (i j : Fin 13) :
      embedding (exactWeight i j) * firstOrder matrix R i j =
        ∑ k : Fin 13, c i j k * ((R i k : ℂ) - R j k) := by
    simp only [firstOrder, c, exactWeightedEntry, matrix, map_mul, embedding_star,
      Finset.mul_sum, mul_assoc]
  have hRight (r k : Fin 13) :
      embedding (exactLinearCoefficient r k) * (R r k : ℂ) =
        (∑ j : Fin 13, c r j k * (R r k : ℂ)) -
          ∑ i : Fin 13, c i r k * (R r k : ℂ) := by
    simp only [exactLinearCoefficient, c, map_sub, map_sum, sub_mul, Finset.sum_mul]
  unfold weightedSum
  simp only [hLeft, hRight]
  exact exchangeRowSums R c

private theorem firstOrderMulI (R : RealMat 12) :
    weightedSum (fun i j => Complex.I * firstOrder matrix R i j) =
      Complex.I * weightedSum (firstOrder matrix R) := by
  simp only [weightedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem witnessWeightKillsFirstOrder (R : RealMat 12)
    (rowZero : ∀ j, R 0 j = 0) (columnZero : ∀ i, R i 0 = 0) :
    witnessWeight (fun i j => Complex.I * firstOrder matrix R i j) = 0 := by
  change (weightedSum (fun i j => Complex.I * firstOrder matrix R i j)).re = 0
  rw [firstOrderMulI, firstOrderExchange, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have hz (r k : Fin 13) :
      (Complex.I * (embedding (exactLinearCoefficient r k) * (R r k : ℂ))).re = 0 := by
    by_cases hr : r = 0
    · subst r
      simp [rowZero]
    by_cases hk : k = 0
    · subst k
      simp [columnZero]
    have h := zeroImaginaryCoefficient r k hr hk
    simp [Complex.mul_re, Complex.mul_im, embedding_apply, h]
  change Complex.reCLM (∑ r : Fin 13, ∑ k : Fin 13,
    Complex.I * (embedding (exactLinearCoefficient r k) * (R r k : ℂ))) = 0
  simp_rw [map_sum]
  simp [hz]

private def coefficient (i j k : Fin 13) (imaginary : Bool) : ℤ :=
  let z := exactMatrix i k * star (exactMatrix j k)
  if imaginary then z.im else 2*z.re + z.im

private theorem tangentEquation (S : RealMat 12) (h : firstOrder matrix S = 0)
    (i j : Fin 13) (imaginary : Bool) :
    (∑ k : Fin 13, (coefficient i j k imaginary : ℝ) * (S i k - S j k)) = 0 := by
  let z (k : Fin 13) := exactMatrix i k * star (exactMatrix j k)
  have he : (∑ k : Fin 13, embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))) = 0 := by
    simpa [firstOrder, z, matrix, embedding_star] using congrFun (congrFun h i) j
  cases imaginary with
  | false =>
    have he' := congrArg Complex.reCLM he
    have result : (∑ k : Fin 13, ((coefficient i j k false : ℝ) / 2) * (S i k - S j k)) = 0 := by
      simp only [map_sum, map_zero] at he'
      change (∑ k, (embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))).re) = 0 at he'
      convert he' using 1
      apply Finset.sum_congr rfl
      intro k _
      simp [coefficient, z, embedding_apply, complexOmega, Complex.mul_re, Complex.add_re,
        Complex.sub_re, Complex.sub_im, Int.cast_add, Int.cast_mul]
      ring_nf
      simp
    have hh := congrArg (fun r : ℝ => 2*r) result
    simp only [Finset.mul_sum, mul_zero] at hh
    convert hh using 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  | true =>
    have he' := congrArg Complex.imCLM he
    have result : (∑ k : Fin 13, (Real.sqrt 3 / 2) *
        ((coefficient i j k true : ℝ) * (S i k - S j k))) = 0 := by
      simp only [map_sum, map_zero] at he'
      change (∑ k, (embedding (z k) * ((S i k : ℂ) - (S j k : ℂ))).im) = 0 at he'
      convert he' using 1
      apply Finset.sum_congr rfl
      intro k _
      simp [coefficient, z, embedding_apply, complexOmega, Complex.mul_im, Complex.add_im,
        Complex.sub_re, Complex.sub_im]
      ring
    rw [← Finset.mul_sum] at result
    exact (mul_eq_zero.mp result).resolve_left (by positivity)

private def coefficientRows : Array (Fin 13 × Fin 13 × Bool) := List.toArray [
  (1, 0, false), (3, 1, false), (2, 1, false), (2, 1, true), (1, 0, true), (3, 1, true), (4, 1, false),
  (4, 1, true), (5, 1, false), (5, 1, true), (6, 1, false), (6, 1, true), (4, 2, false), (2, 0, false),
  (4, 2, true), (2, 0, true), (5, 2, false), (5, 2, true), (3, 2, false), (3, 2, true), (6, 2, false),
  (6, 2, true), (7, 1, false), (7, 1, true), (3, 0, false), (5, 3, false), (5, 3, true), (4, 3, false),
  (4, 3, true), (6, 3, false), (6, 3, true), (3, 0, true), (7, 2, false), (7, 2, true), (7, 3, false),
  (7, 3, true), (5, 4, true), (6, 4, false), (6, 4, true), (4, 0, true), (4, 0, false), (5, 4, false),
  (7, 4, false), (7, 4, true), (8, 1, false), (8, 1, true), (8, 2, false), (8, 2, true), (5, 0, false),
  (5, 0, true), (7, 5, false), (7, 5, true), (6, 5, false), (6, 5, true), (8, 3, false), (8, 3, true),
  (8, 4, false), (8, 4, true), (8, 5, false), (8, 5, true), (7, 6, false), (6, 0, false), (7, 6, true),
  (6, 0, true), (9, 1, false), (9, 1, true), (8, 6, false), (8, 6, true), (9, 2, false), (9, 2, true),
  (9, 3, false), (9, 3, true), (7, 0, true), (8, 7, true), (7, 0, false), (9, 4, false), (9, 4, true),
  (9, 5, false), (8, 7, false), (9, 5, true), (9, 6, true), (9, 6, false), (9, 7, false), (9, 7, true),
  (8, 0, false), (8, 0, true), (9, 8, false), (10, 1, false), (9, 8, true), (10, 1, true), (10, 2, false),
  (10, 2, true), (10, 3, false), (10, 3, true), (10, 4, false), (10, 4, true), (9, 0, false), (9, 0, true),
  (10, 5, false), (10, 5, true), (10, 6, false), (10, 6, true), (10, 7, false), (10, 7, true), (10, 8, false),
  (10, 8, true), (10, 9, false), (10, 9, true), (10, 0, false), (11, 1, false), (11, 1, true), (10, 0, true),
  (11, 2, false), (11, 2, true), (11, 3, false), (11, 3, true), (11, 4, false), (11, 4, true), (11, 5, false),
  (11, 5, true), (11, 0, true), (11, 0, false), (11, 6, false), (11, 6, true), (11, 7, false), (11, 7, true),
  (11, 8, false), (11, 8, true), (11, 9, false), (11, 9, true), (11, 10, false), (12, 1, false), (12, 0, true),
  (12, 0, false), (12, 2, false), (12, 2, true), (12, 1, true), (12, 3, false), (12, 3, true), (12, 4, false),
  (12, 4, true), (12, 5, false), (12, 5, true)]

private def indexRow (column : Fin 143) : Fin 13 := Fin.ofNat 13 (column.val / 12 + 1)
private def indexColumn (column : Fin 143) : Fin 13 := Fin.ofNat 13 (column.val % 12 + 1)

private def minor : Matrix (Fin 143) (Fin 143) ℤ := fun row col =>
  let (i, k, imaginary) := coefficientRows[row.val]!
  let r := indexRow col
  coefficient i k (indexColumn col) imaginary *
    ((if i = r then 1 else 0) - if k = r then 1 else 0)

private def coreOrder : Fin 12 × Fin 12 ≃ Fin 144 := finProdFinEquiv

private theorem indexRowAgree (j : Fin 143) :
    indexRow j = (coreOrder.symm j.castSucc).1.succ := by
  apply Fin.ext
  change (j.val / 12 + 1) % 13 = j.val / 12 + 1
  have h := j.isLt
  omega

private theorem indexColumnAgree (j : Fin 143) :
    indexColumn j = (coreOrder.symm j.castSucc).2.succ := by
  apply Fin.ext
  change (j.val % 12 + 1) % 13 = j.val % 12 + 1
  omega

private theorem sumCore (f : Fin 13 → Fin 13 → ℝ) (lastZero : f 12 12 = 0) :
    (∑ c : Fin 143, f (indexRow c) (indexColumn c)) =
      ∑ r : Fin 12, ∑ c : Fin 12, f r.succ c.succ := by
  let g (k : Fin 144) := f (coreOrder.symm k).1.succ (coreOrder.symm k).2.succ
  have gLast : g (Fin.last 143) = 0 := by
    change f 12 12 = _
    exact lastZero
  calc
    _ = ∑ k : Fin 143, g k.castSucc := by simp [g,indexRowAgree,indexColumnAgree]
    _ = ∑ k : Fin 144, g k := by
      have h := Fin.sum_univ_castSucc g
      rw [gLast, add_zero] at h
      exact h.symm
    _ = ∑ rc : Fin 12 × Fin 12, f rc.1.succ rc.2.succ := by
      have h := Equiv.sum_comp coreOrder g
      rw [← h]
      simp [g]
    _ = _ := Fintype.sum_prod_type _

private theorem selectCoreRow (S : RealMat 12) (k : Fin 13) (i : Fin 13)
    (rowZero : ∀ c, S 0 c = 0) :
    (∑ r : Fin 12, (if i = r.succ then (1 : ℝ) else 0) * S r.succ k) = S i k := by
  have zeroTerm : (if i = 0 then (1 : ℝ) else 0) * S 0 k = 0 := by simp [rowZero]
  have fullSum : (∑ r : Fin 13, (if i = r then (1 : ℝ) else 0) * S r k) = S i k := by
    classical
    simp [ite_mul]
  rw [Fin.sum_univ_succ, zeroTerm, zero_add] at fullSum
  exact fullSum

private theorem coreEquation (S : RealMat 12) (i k : Fin 13) (imaginary : Bool)
    (rowZero : ∀ c, S 0 c = 0) (colZero : ∀ r, S r 0 = 0) :
    (∑ r : Fin 12, ∑ j : Fin 12, (coefficient i k j.succ imaginary : ℝ) *
          ((if i = r.succ then 1 else 0) - (if k = r.succ then 1 else 0)) * S r.succ j.succ) =
      ∑ j : Fin 13, (coefficient i k j imaginary : ℝ) * (S i j - S k j) := by
  rw [Finset.sum_comm, Fin.sum_univ_succ
    (fun j : Fin 13 => (coefficient i k j imaginary : ℝ) * (S i j - S k j))]
  simp only [colZero, sub_self, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_assoc, sub_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, selectCoreRow S j.succ i rowZero,
    selectCoreRow S j.succ k rowZero]

private theorem tangentWithLastZero (nonzeroDet : (minor.map (Int.castRingHom ℝ)).det ≠ 0) (S : RealMat 12) (linearity : firstOrder matrix S = 0)
    (rowZero : ∀ c, S 0 c = 0) (colZero : ∀ r, S r 0 = 0) (lastZero : S 12 12 = 0) :
    S = 0 := by
  let v (j : Fin 143) := S (indexRow j) (indexColumn j)
  have kernel : (minor.map (Int.castRingHom ℝ)) *ᵥ v = 0 := by
    funext row
    let i := (coefficientRows[row.val]!).1
    let k := (coefficientRows[row.val]!).2.1
    let b := (coefficientRows[row.val]!).2.2
    let f (r j : Fin 13) :=
       (coefficient i k j b : ℝ) * ((if i = r then 1 else 0) - if k = r then 1 else 0) * S r j
    have fLast : f 12 12 = 0 := by simp [f,lastZero]
    change (∑ j : Fin 143, ((minor row j : ℤ) : ℝ) * v j) = _
    have hh (j : Fin 143) : ((minor row j : ℤ) : ℝ) * v j =
        f (indexRow j) (indexColumn j) := by
      simp [minor, v, f, i, k, b, Int.cast_mul, Int.cast_sub]
    simp_rw [hh]
    rw [sumCore f fLast]
    simpa [f, coreEquation S i k b rowZero colZero] using tangentEquation S linearity i k b
  have vzero : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero nonzeroDet kernel
  funext i j
  by_cases iZero : i = 0
  · subst i
    exact rowZero j
  by_cases jZero : j = 0
  · subst j
    exact colZero i
  let r : Fin 12 := i.pred iZero
  let c : Fin 12 := j.pred jZero
  let k : Fin 144 := coreOrder (r,c)
  have ri : (coreOrder.symm k).1.succ = i := by simp [k,r]
  have cj : (coreOrder.symm k).2.succ = j := by simp [k,c]
  by_cases last : k = Fin.last 143
  · rw [last] at ri cj
    have hi : i = 12 := ri.symm
    have hj : j = 12 := cj.symm
    simpa [hi,hj] using lastZero
  · let w := k.castPred last
    have w_eq : w.castSucc = k := Fin.castSucc_castPred _ _
    have hi : indexRow w = i := by rw [indexRowAgree, w_eq, ri]
    have hj : indexColumn w = j := by rw [indexColumnAgree, w_eq, cj]
    simpa [v, hi, hj] using congrFun vzero w

private local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def minorMod : Matrix (Fin 143) (Fin 143) (ZMod 101) :=
  minor.map (Int.castRingHom (ZMod 101))

/- Each word stores up to 16 residues in consecutive bytes, low byte first.
   The strictly lower part is stored by rows and the upper part by columns. -/
private def lowerRows : Array (Array ℕ) := List.toArray [
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 0
  (List.toArray [0x64, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 1
  (List.toArray [0x64, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 2
  (List.toArray [0x640000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 3
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 4
  (List.toArray [0x5331024300, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 5
  (List.toArray [0x345f19002364, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 6
  (List.toArray [0x33331a19000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 7
  (List.toArray [0x6157331804612233, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 8
  (List.toArray [0x20351c321100002232, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 9
  (List.toArray [0x262e2f49340e62032133, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 10
  (List.toArray [0x533f37354e325501644432, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 11
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 12
  (List.toArray [0x64000000000000000000000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 13
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 14
  (List.toArray [0x640000000000000000000000000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 15
  (List.toArray [0x17021a32000000000000000000000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 16
  (List.toArray [0x1a641933000000000000000000000000, 0x22,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 17
  (List.toArray [0x1a311901000000000000000000000000, 0x243,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 18
  (List.toArray [0x18321900000000000000000000000000, 0x4d5f01,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 19
  (List.toArray [0x2310032000000000000000000000000, 0x22372a43,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 20
  (List.toArray [0x63340033000000000000000000000000, 0x6444153401,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 21
  (List.toArray [0x283d541113036445314a320f63022133, 0x2833405c0207,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 22
  (List.toArray [0x52135a0b57243703144f332332004432, 0x11084a340a5f50,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 23
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 24
  (List.toArray [0x0, 0x330000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 25
  (List.toArray [0x0, 0x3320000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 26
  (List.toArray [0x0, 0x2304640000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 27
  (List.toArray [0x0, 0x632202000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 28
  (List.toArray [0x0, 0x31015360330000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 29
  (List.toArray [0x0, 0x5264021101320000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 30
  (List.toArray [0x0, 0x432931024363000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 31
  (List.toArray [0x3300032000000000000000000000000, 0x310c0e2b553e501b34403d3358122f20,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 32
  (List.toArray [0x1330033000000000000000000000000, 0x5a56180f3c23014e103841323e403943,
    0x55, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 33
  (List.toArray [0x0, 0x47621b4d626460330000000000000000,
    0x5b06, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 34
  (List.toArray [0x0, 0x1101344b012201320000000000000000,
    0x2b1806, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 35
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 36
  (List.toArray [0x0, 0x0,
    0x6400000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 37
  (List.toArray [0x0, 0x0,
    0x640100000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 38
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 39
  (List.toArray [0x0, 0x0,
    0x5e03636300000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 40
  (List.toArray [0x0, 0x0,
    0x16301636400000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 41
  (List.toArray [0x0, 0x0,
    0x3d646332016400000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 42
  (List.toArray [0x0, 0x0,
    0xa0b640034640100000000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 43
  (List.toArray [0x392c4c19270e49263559006062036401, 0x11423b4a365c2f11185563314510123f,
    0x7595b5c392618580e2f3f2a, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 44
  (List.toArray [0x491c1b260b0a4163645232014300, 0x3b0a0c1639292c481461236020400000,
    0x523c3a33314119635f24204239, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 45
  (List.toArray [0x4e314c64000000000000000000000000, 0x575c2d6317144f28151853202e365964,
    0x146571a4f232a62583d245e5358, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 46
  (List.toArray [0x17331900000000000000000000000000, 0x75a5a3a265c0032500f2c1e62510001,
    0x5c4b5b1f3d5d2c1b2a5b47145e0555, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 47
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 48
  (List.toArray [0x0, 0x0,
    0x0, 0x64,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 49
  (List.toArray [0x0, 0x0,
    0x0, 0x3002,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 50
  (List.toArray [0x0, 0x0,
    0x0, 0x3300,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 51
  (List.toArray [0x0, 0x0,
    0x0, 0x343002,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 52
  (List.toArray [0x0, 0x0,
    0x0, 0x4300323300,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 53
  (List.toArray [0x0, 0x33641300000000010000000000000000,
    0x4125614605464f1f3d2a641423520000, 0x7615544094e,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 54
  (List.toArray [0x0, 0x47005132012163000000000000000000,
    0x514e03435f2450633f3c383641600137, 0x3335172d0a582f,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 55
  (List.toArray [0x0, 0x0,
    0x270147443f5b27016400016300000000, 0x1c58532757021645,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 56
  (List.toArray [0x0, 0x0,
    0x1c2a01223b3726000164010000000000, 0x10603e40455b5a272b,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 57
  (List.toArray [0x0, 0x0,
    0x0, 0x5230325b370300343101,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 58
  (List.toArray [0x0, 0x0,
    0x0, 0x205d063a37332264333101,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 59
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 60
  (List.toArray [0x0, 0x0,
    0x0, 0x33000000000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 61
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 62
  (List.toArray [0x0, 0x0,
    0x0, 0x26432000000000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 63
  (List.toArray [0x5f062e3733235816591c342603624301, 0x3d091f026144041a583a2f240a561e04,
    0x212b2b17044b21283d0321341b0d2a5e, 0x1a3803291b1c55571a2a0450435b212a,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 64
  (List.toArray [0xa5b63395c3b524a321133642200, 0x5f5a07561e6047014158260903060000,
    0x173f3a0231340a1855124f2047315d45, 0xe400f141e195e641c331b3c042f1d2c,
    0x4, 0x0,
    0x0, 0x0,
    0x0]), -- 65
  (List.toArray [0x0, 0x0,
    0x0, 0x31000133000000000000000000000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 66
  (List.toArray [0x0, 0x0,
    0x0, 0x32320033000000000000000000000000,
    0x110000, 0x0,
    0x0, 0x0,
    0x0]), -- 67
  (List.toArray [0x18341a64000000000000000000000000, 0x2121645c3f3236520410453d5d643044,
    0x4d05044e1b2f06446048166353624f23, 0x2a17612f012c48002060355d1239365a,
    0x645f3916, 0x0,
    0x0, 0x0,
    0x0]), -- 68
  (List.toArray [0x4e324c00000000000000000000000000, 0x4f085c2747482527035f332953273042,
    0x3c3d425344541347024d61240746292d, 0x14391f621f581d041d07585533051a4d,
    0x4840584e4c, 0x0,
    0x0, 0x0,
    0x0]), -- 69
  (List.toArray [0x0, 0x5511474d614261010000000000000000,
    0x28300f2e491807001f285f1c39541a5c, 0x35395702632f05214e1312023746213d,
    0x4b4964534238, 0x0,
    0x0, 0x0,
    0x0]), -- 70
  (List.toArray [0x0, 0x5c53311a644402000000000000000000,
    0x542436332050b110f10373a33326310, 0x555611204f0d49512c0a3e374a041a42,
    0x1b6342440a0454, 0x0,
    0x0, 0x0,
    0x0]), -- 71
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 72
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x640000000000000000, 0x0,
    0x0, 0x0,
    0x0]), -- 73
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x640000000000000000, 0x0,
    0x0, 0x0,
    0x0]), -- 74
  (List.toArray [0x0, 0x0,
    0x315f1f57501a36356200646300000000, 0x446235053842184228420b4045312d53,
    0x14362431085d550d07501b, 0x0,
    0x0, 0x0,
    0x0]), -- 75
  (List.toArray [0x0, 0x0,
    0x513e211a444033336401640000000000, 0x400a283a4120310f5654595745542f21,
    0x1445f511d20282d1d400e07, 0x0,
    0x0, 0x0,
    0x0]), -- 76
  (List.toArray [0x0, 0x0,
    0x0, 0x4e182c0c4209205734142c3f00313201,
    0x613945535e162916432f0e400e, 0x0,
    0x0, 0x0,
    0x0]), -- 77
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x100640000000000000000, 0x0,
    0x0, 0x0,
    0x0]), -- 78
  (List.toArray [0x0, 0x0,
    0x0, 0x3b0a5d1a1c130f5e4109014301323201,
    0x58220c5b592a643636490d2a2f620a, 0x0,
    0x0, 0x0,
    0x0]), -- 79
  (List.toArray [0x0, 0x0,
    0x0, 0x31630133000000000000000000000000,
    0x1957151b53640a1750425164452c5f0d, 0x0,
    0x0, 0x0,
    0x0]), -- 80
  (List.toArray [0x0, 0x0,
    0x0, 0x32300033000000000000000000000000,
    0xc51052027164d5561124314285e2e41, 0x0,
    0x0, 0x0,
    0x0]), -- 81
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0xc1334314b0001640000000000000000, 0x642f,
    0x0, 0x0,
    0x0]), -- 82
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x5f20344b4b0100640000000000000000, 0x2b5a3f,
    0x0, 0x0,
    0x0]), -- 83
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 84
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 85
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x10100000000,
    0x0, 0x0,
    0x0]), -- 86
  (List.toArray [0x85d64015f0b01556363312718022133, 0x34274317374b2e0a385a054d3e243d3e,
    0x4654515a302b43613c372e08094d2453, 0x39245c334716365735323b0a333f411b,
    0x31d38185e4b3b18121c00295b1c0c32, 0x5f210b160f140b,
    0x0, 0x0,
    0x0]), -- 87
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 88
  (List.toArray [0x6203333208373b4c5d5e32594a022133, 0x540b5e561e604750182127174a500f02,
    0x31642143154f38553a5f5f0b2f624a4f, 0x34605853461a286212425b513d474d5b,
    0x2e0963322f363e34066248123a386160, 0x1a4f340d3305373605,
    0x0, 0x0,
    0x0]), -- 89
  (List.toArray [0x300032000000000000000000000000, 0x33363d2103595451235b2b155e4c2b01,
    0x222b3027531d624613175d1f4b2b4911, 0x70953360a1b6045333f562760170a0e,
    0x404825062f2a5e6145542f2161474e38, 0x4013490d2c4631085d0d,
    0x0, 0x0,
    0x0]), -- 90
  (List.toArray [0x320032000000000000000000000000, 0x24325e1a0f52582f0207342954153343,
    0x4d594d0a396063312f20224f60072d3c, 0x3b0f0a30632c0a2453365f3a5d102860,
    0x303c4b1c3d4a3d591325644b042e5028, 0x12a5d3c6263101a1f6202,
    0x0, 0x0,
    0x0]), -- 91
  (List.toArray [0x0, 0x5521094b343301330000000000000000,
    0x2a38161e1b0e44413f575f49633c3a08, 0x37194052264632553f0c3c0661073306,
    0x3c3d0823470851263756050c4160122d, 0x224e2058064c52030e225a07,
    0x0, 0x0,
    0x0]), -- 92
  (List.toArray [0x0, 0x5321094d301062330000000000000000,
    0x2d5962180659340254470f1c48231808, 0x530a1f636347350e4620275d4f3e1f60,
    0xb5d06530b493e224a1d195437515d42, 0x12153d52350e03165651343041,
    0x0, 0x0,
    0x0]), -- 93
  (List.toArray [0x0, 0x0,
    0x5e615b3e484940016332016400000000, 0x642c230a2d024c2e3f52471754583322,
    0x411a353c2d360305522b12430e342d4b, 0x2f4d1f5e212d035d495a601e2612,
    0x0, 0x0,
    0x0]), -- 94
  (List.toArray [0x0, 0x0,
    0x124b22623b3758006332016400000000, 0x4b40003c4d273c280f573141214c432b,
    0x164b013e5e5b2504362f071602501e39, 0x601931601b3c28271f18410d241d02,
    0x0, 0x0,
    0x0]), -- 95
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 96
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 97
  (List.toArray [0x0, 0x0,
    0x0, 0x19190814170e34522d1b362431013364,
    0xe52283f53474b194a2d31646064153c, 0x5e2e116357283740203d1e163d5f0f0d,
    0x314b, 0x0,
    0x0]), -- 98
  (List.toArray [0x0, 0x0,
    0x0, 0x25541452443237600f09014532013101,
    0xf3c51495e2b4160213807592f0a0438, 0x16233a59274a47252226200e26343708,
    0x56494e, 0x0,
    0x0]), -- 99
  (List.toArray [0x0, 0x0,
    0x0, 0x34340032000000000000000000000000,
    0x4a12484203533015383704270c2b4558, 0x620a613f353756620e445c06343e2e47,
    0x4302224e, 0x0,
    0x0]), -- 100
  (List.toArray [0x0, 0x0,
    0x0, 0x33330033000000000000000000000000,
    0x245437261a015a1a3c59125e3a180658, 0x564f574c2544382426364c2004234c16,
    0x3b3c3e6301, 0x0,
    0x0]), -- 101
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x15644390d3364010000000000000000, 0x29545f5e1e422464531b3d395d372a49,
    0x291c30183349, 0x0,
    0x0]), -- 102
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x1c150d053e3301640000000000000000, 0x5b123a1f0f0a60012d4d513557025c27,
    0x125c4814540b48, 0x0,
    0x0]), -- 103
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x4d3d4f15181328475700303300000000,
    0x361e26092926331f, 0x0,
    0x0]), -- 104
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x605f3549605500640000323300000000,
    0x1f472d44253a62554a, 0x0,
    0x0]), -- 105
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x2f3920332e2703003033, 0x0,
    0x0]), -- 106
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x23124348160c1c00003233, 0x0,
    0x0]), -- 107
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 108
  (List.toArray [0x2e37005e58162435315e4e622233, 0x374a08133f28260661155e0122440000,
    0x5f2d2d1002392804512438185a5b1542, 0x4b401f4f561e4d2918130b0840006342,
    0x42023414e224d192a3f1f625d293340, 0x3d26410660522306390d5d213e400764,
    0x21475a2b2c1d393b24083c1c05, 0x0,
    0x0]), -- 109
  (List.toArray [0x2d380d58560c44470335333c4d644333, 0x1a40610163220204333108205d5f4e47,
    0x325d3e0e43483a13152d260e2d641b61, 0x1249300d5802472850062f292b1f362c,
    0x391051023863326030564f134c113726, 0x3d383e202863210231600d10115b430f,
    0x160c5e0643035751213c290a2641, 0x0,
    0x0]), -- 110
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x1000000000000000000000000, 0x0,
    0x0]), -- 111
  (List.toArray [0x19031a32000000000000000000000000, 0x432906120a1562551413194602324242,
    0x604349124b273b013d3e530918392e33, 0x49470f03331841063859331246495514,
    0x52235f215e5c0a533659111821192f55, 0x2c2d3d62042a1254413f3e2a410f582e,
    0x375e494e4329425f1f0d3d252f0d4f4d, 0x0,
    0x0]), -- 112
  (List.toArray [0x4b004c32000000000000000000000000, 0x37344e0b500854460a56590a0d503100,
    0x33154d2c290d13635a6326210f0f232e, 0x250b2158000703620e216362434b302d,
    0x3818153227335a022a2e271c56012241, 0x5f54140e394207444e29380c1e191e35,
    0x12d5039044b50152b1d2b39420b2f51, 0x1f,
    0x0]), -- 113
  (List.toArray [0x0, 0x3121f1a325401330000000000000000,
    0x2d0a1e1e1e2d011d0a0b1e4e2d562f0b, 0x2e082b535302601e575c260f2f372821,
    0x421c4e1a5e0f634948434c2a4c305544, 0x1e394904520c2732613a0212351b4a2f,
    0x5d3326453f284d1e5e501909015a4e41, 0x4729,
    0x0]), -- 114
  (List.toArray [0x0, 0x9331e4c331101330000000000000000,
    0x1b2a145f544c350113334f2245573b40, 0x6421232d24513908164f440c27484840,
    0x29371a49441f5254130b06210822120c, 0x281833291554613a206045064f051c13,
    0x405e61583125024f6104513a1c3a4a21, 0xb6406,
    0x0]), -- 115
  (List.toArray [0x0, 0x0,
    0x460b273a051241340034636400000000, 0x49141a5b2227531b24115f36391c4f1f,
    0x273b1e5a2312612d450a2a5432430540, 0x4f53243b1e023d1659570c1e27234043,
    0x5c4614203d5f000f131628122b3d0430, 0x1d494158,
    0x0]), -- 116
  (List.toArray [0x0, 0x0,
    0xe5822632e0940330032006400000000, 0x4e540639435e0721593f472b641f2738,
    0x525a190406552e3f250e4a1918523944, 0x484b4a412a5348103d395f313b0e4145,
    0x6114022858194930334a61373e5b5f55, 0x1b58314810,
    0x0]), -- 117
  (List.toArray [0x0, 0x0,
    0x0, 0x283e4c093f19624822521a0034310264,
    0x2b1816184408003a172762084f162a0d, 0x5c570d24483625641b54515f141c3c2f,
    0x5c41545a432d1d0c4b00512536483814, 0x161259000742,
    0x0]), -- 118
  (List.toArray [0x0, 0x0,
    0x0, 0x38432d3f28253d3e550a486332326401,
    0xf3a1457580d3714605e5e0d561a304d, 0x510175e5437010948485611155b5d1d,
    0x450d04461b431e2e0563225f4c601845, 0x2d0c2432542b2e,
    0x0]), -- 119
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 120
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x10000000000000000,
    0x0]), -- 121
  (List.toArray [0x0, 0x0,
    0x0, 0x64320032000000000000000000000000,
    0x10502d01270c375f29043e4c112f1c58, 0x125b331931121b4657111b0745390d3d,
    0x421310323a373931550c11222a38163e, 0x5c473845410f48102256,
    0x0]), -- 122
  (List.toArray [0x0, 0x0,
    0x0, 0x63620133000000000000000000000000,
    0x23d295a36274034224a612c1340360d, 0x1a0123600e303e24593e2220233f5b38,
    0x55364f471905410e42590028365b3e41, 0x2f1b3f2e4814580607280b,
    0x0]), -- 123
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x531c5e60413164010000000000000000, 0x5e5e1618391c4e210f4f083452440f26,
    0x630e0d4b3f0a34075e19075c3a49330a, 0x54d0403030821503b643149,
    0x0]), -- 124
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x414152600d3300640000000000000000, 0x3e3d5f0353123162353006323256134e,
    0x3d140b240d584d4e413051572e385d10, 0x39400c0908213c5a144712090e,
    0x0]), -- 125
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x504b0d30491a36375033333300000000,
    0x5025480041161a464d05580b6164491c, 0x64001e2b2a1b410c51472f490f61,
    0x0]), -- 126
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x35580302450d32355033313300000000,
    0x544422236013203a5b51503c53274761, 0x15504f4418173b16524b0104561e3c,
    0x0]), -- 127
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x6052e27120e255f2d08355018293333, 0xe62084439430d250224250e32501c4f,
    0x0]), -- 128
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x4350070d510d0f0f425d4f1818293133, 0x1a0c2d4b3d59412f372d100b0301252c,
    0x1a]), -- 129
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0xd621702000000000000000000000000, 0x5f593e17572d3615395b5206524f1318,
    0x929]), -- 130
  (List.toArray [0x23421550325f334e0001315d4c642233, 0x5a4e216206645f155806580a0f311b2c,
    0x514b4652390a00631946563e02516362, 0x442445152c265e4a4e401a472229420f,
    0x38172941432c561222121b0815111508, 0x440f17465b23390c53463c0754354e13,
    0x49363d321b3548285325373d194f0933, 0x2d490435305d0d3f2f6240395e1c1e62,
    0x463237]), -- 131
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 132
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x100000000]), -- 133
  (List.toArray [0x1a021a32000000000000000000000000, 0x16164e055f563d5719200e645b2f3d63,
    0x573a54023d41492d450d4d3b2f414420, 0x3a2d034e0d1c193a59460a0d2d00614a,
    0x3935001f453740251103553b3a08015b, 0x454c145e436145183728145c4f203349,
    0x4d1d620b52381a1e2c023a3b21296019, 0x15131e2d48135a35612f5702391f3232,
    0x54541216410a]), -- 134
  (List.toArray [0x4c014c32000000000000000000000000, 0x43509192c04221f27430a145c183821,
    0x412d3f032d2d2d4a4c2e1f0e46321527, 0x630f4826333d4c2f3a454b232d014d3d,
    0x2a412032393b19311b054b5f125e2258, 0x1c212e381c5b2e34042f514e02356037,
    0x603e48573c0403203627135f423e1f3e, 0x433f2d64202435250b4a03441b640e29,
    0x545511041b45]), -- 135
  (List.toArray [0x4f164223601637622232330a1a644333, 0x575b5955203e45215d614150352d0952,
    0x575e3c26262a4c000c5c1d2701502a4b, 0x62201e2c472e11343f270b614b48090a,
    0x4f314f0d0811260355513534373a1938, 0xb0e3b3347184b22553e340e4e553f11,
    0x5f5a3a630e201d39360b3507080d5650, 0x4d19104d015f0f5f1456190761466262,
    0x222343580156]), -- 136
  (List.toArray [0x0, 0x5f213a032e0001330000000000000000,
    0x53623363301f152c47500f023d223145, 0x59433406571e631c28444d4f331a365b,
    0x165c552e3b5f50105f540a4a25030630, 0x3a3907632f141f60264054560a1b2108,
    0x3a1e56173956230741484e612f10182f, 0x73d2f6200012a46395d641f0f344508,
    0x4c0331532244125249]), -- 137
  (List.toArray [0x0, 0xe445101310001330000000000000000,
    0x48011953152e49172b264a0829033217, 0x452d55225c5e191e44495510172e1d23,
    0x5c0052112a2615295c083e162e37154f, 0x345494d0330365935253f12640e2945,
    0x4810575e213962353556574d254c442d, 0x324752553b56562d290d572f341b0e56,
    0x451b023111452114494d]), -- 138
  (List.toArray [0x0, 0x0,
    0x58164a3b495d3d326035636400000000, 0x3e4809325a14305e311834505b591061,
    0x214a382643070a5801041d0d63170147, 0x411d295e100a293d575642561e2e1a61,
    0x4c2c4c0029241f372e335b5560012122, 0x2e080258281c480c2547021b38213b1c,
    0x37230101642123435d3a33]), -- 139
  (List.toArray [0x0, 0x0,
    0x4b0b16342c4040330132006400000000, 0x72a57511d334f555b33023e44424037,
    0x102b3a5f001d2f60550d1f2412305807, 0x371b1f3b5f552e362b3142223e133a29,
    0xe1a1848124e483f013c563e22532a5f, 0x290b542627371a4b0d07531242403709,
    0x3c0f213302640001005f2933]), -- 140
  (List.toArray [0x0, 0x0,
    0x0, 0x2e56490932194025425b502334320264,
    0x113401183a314c5747394d4209074e15, 0x3a133c24080e321f50135f2253535b01,
    0x3e012432482c1f58530e224019480257, 0x26103a1f3a4e49462f441f642c171f5f,
    0x1625a29350363202244234c1e]), -- 141
  (List.toArray [0x0, 0x0,
    0x0, 0x61014285b622a38220a486333326401,
    0x505c50615c441761615a63133e3a1d56, 0x3f4b343748111239081024332f195f51,
    0x5e5f0153075909216423286233474c12, 0x15444f5b0e0b1c5d2d1c264e37150651,
    0x3225391e426364012120443e060a]) -- 142
]

private def upperColumns : Array (Array ℕ) := List.toArray [
  (List.toArray [0x2, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 0
  (List.toArray [0x302, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 1
  (List.toArray [0x10302, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 2
  (List.toArray [0x4040302, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 3
  (List.toArray [0x164006364, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 4
  (List.toArray [0x630164006364, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 5
  (List.toArray [0x21430101010064, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 6
  (List.toArray [0x6225440000646163, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 7
  (List.toArray [0x390261000061620063, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 8
  (List.toArray [0x2228021f446401000164, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 9
  (List.toArray [0x4160456429426401006364, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 10
  (List.toArray [0x48344c270040246464630064, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 11
  (List.toArray [0x630a305c4f0002640002020000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 12
  (List.toArray [0x4020a305c4f0002640002020000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 13
  (List.toArray [0x6402012d3e19223364010002010000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 14
  (List.toArray [0x10162645b3509160063010063630000, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 15
  (List.toArray [0x63640001230e22383362020000640000, 0x62,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 16
  (List.toArray [0x10001230e22383362020000640000, 0x4332,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 17
  (List.toArray [0x640064635b3509160063010063630000, 0x600331,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 18
  (List.toArray [0x201020138274c433201640063640000, 0x19014332,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 19
  (List.toArray [0x100012d3e19223364010002010000, 0x53f634532,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 20
  (List.toArray [0x64000138274c433201640063640000, 0x4444a046237,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 21
  (List.toArray [0x100626338274c433201640063640000, 0x24063860094138,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 22
  (List.toArray [0x646464014257432d3203630000010000, 0x160b613531632164,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 23
  (List.toArray [0x5b2f2915341e440000000200, 0x21c3e024c30020000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 24
  (List.toArray [0x536454463222440000006400, 0x32641f38631d4e640000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 25
  (List.toArray [0x1c374d0a6425420000006400, 0x5f3464322f631935630000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 26
  (List.toArray [0x1c374d0a6425420000006400, 0x21023264581d000419010000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 27
  (List.toArray [0x1201111f3343210000000100, 0x61630033013f31631935630000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 28
  (List.toArray [0x492e185b0140230000000100, 0x3060205b03631c1f024817010000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 29
  (List.toArray [0x536454463222440000006400, 0x6605f1f0232640f1d024817010000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 30
  (List.toArray [0x5b2f2915341e440000000200, 0x61103160645f02631542631d4e640000,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 31
  (List.toArray [0xa363c503147210000006300, 0x4f340503000002603e631d4e640000,
    0x1d, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 32
  (List.toArray [0xa363c503147210000006300, 0x4f3401010033015023024817010000,
    0x5321, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 33
  (List.toArray [0x492e185b0140230000000100, 0x1f4d3907240830011523631935630000,
    0x1e0615, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 34
  (List.toArray [0x1c374d0a6425420000006400, 0x23370703003264392b024817010000,
    0x8240300, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 35
  (List.toArray [0x202571125186402000000000000, 0x634c040402000000245b635f4c644332,
    0x6447221b64, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 36
  (List.toArray [0x63630e54404d0163000000000000, 0x2111360301000000410a020619012233,
    0x1004b0e1226, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 37
  (List.toArray [0x10164640e54404d0163000000000000, 0x423b330101000000606100271b012233,
    0x636300442b1a24, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 38
  (List.toArray [0x646401015917355d3464000000000000, 0x44542f62640000000c64003e4a644332,
    0x102016414083830, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 39
  (List.toArray [0x10164641a3d0b553264000000000000, 0x423b3301010000000d5a00271b012233,
    0x20002020160416335, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 40
  (List.toArray [0x64646464571125186402000000000000, 0x423b3301010000002d1a024463000000,
    0x5d0c0163640138265613, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 41
  (List.toArray [0x2020e54404d0163000000000000, 0x21113603010000005643635f4c644332,
    0xb08616402030125285853, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 42
  (List.toArray [0x646464645917355d3464000000000000, 0x232a3264640000003415024463000000,
    0x3c48025d6463626408640931, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 43
  (List.toArray [0x646464640c4e30083101000000000000, 0x232a3264640000005807024463000000,
    0x3c401a630201020100402b3653, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 44
  (List.toArray [0x1016464571125186402000000000000, 0x2196161630000002e1400271b012233,
    0x2d025a18065b64000064182f571a, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 45
  (List.toArray [0x2021a3d0b553264000000000000, 0x219616163000000033c635f4c644332,
    0x174e3c35495f0801636300140e0f3f, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 46
  (List.toArray [0x10164644b285a103301000000000000, 0x2196161630000001c1b00271b012233,
    0xf563045050a085f6402020161190e09, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 47
  (List.toArray [0x440421640000000000000000, 0x23406363420464005c2d636026622364,
    0x1084a154f196304000001014b463541, 0x64,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 48
  (List.toArray [0xe5440630000000000000000, 0x213d636142630100334c631c3b634463,
    0xd3544335750020000000000351b4a15, 0x6363,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 49
  (List.toArray [0x571125020000000000000000, 0x2340636342046400074f02053f034201,
    0x52101a1b0e156300000000003e310b31, 0x20202,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 50
  (List.toArray [0xe5440630000000000000000, 0x42250202236101001d6402492a022102,
    0x5e5a3e46410400040000010127594a24, 0x2006363,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 51
  (List.toArray [0xe5440630000000000000000, 0x44280204230264005322004450644401,
    0x2a3c3b28164c026100006464471b161d, 0x3464620001,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 52
  (List.toArray [0x2f501f640000000000000000, 0x203000200066300380c636026622364,
    0x3c034b1124610061000064640c3d4030, 0x420200000202,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 53
  (List.toArray [0x361546010000000000000000, 0x4225020223610100384d002115012164,
    0x37505d5f2461006100006464482c5a57, 0xb233501626363,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 54
  (List.toArray [0x2f501f640000000000000000, 0x44280204230264005c5a02492a022102,
    0x1127173b4f19630400000101044e3b63, 0x5f15236363040201,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 55
  (List.toArray [0x216144010000000000000000, 0x2340636342046400142c002115012164,
    0x33150b195750020000000000482d5163, 0x4d5835023164030064,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 56
  (List.toArray [0x361546010000000000000000, 0x4428020423026400090b631c3b634463,
    0x425b1455410400040000010103532650, 0x31500c06633101640001,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 57
  (List.toArray [0x361546010000000000000000, 0x63620063005f0200090b631c3b634463,
    0x404607350e1563000000000059033545, 0x534b1f2036003464640001,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 58
  (List.toArray [0x216144010000000000000000, 0x213d636142630100340202492a022102,
    0x440d5415246100610000646415242e39, 0x180057113527006202006363,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 59
  (List.toArray [0x546400000000000000000000, 0x23536400000000001c4a006400000000,
    0x14016160764006300006400452b2132, 0x63280717282425440200000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 60
  (List.toArray [0x110100000000000000000000, 0x23f630000000000491b000100000000,
    0x4b600d6107640063000064001a1a003f, 0x26352420a251e5d446400000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 61
  (List.toArray [0x416300000000000000000000, 0x42120100000000004a22006400000000,
    0x4c240152643804630002020018173a39, 0x6431645e0d3a3e4221216300000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 62
  (List.toArray [0x110100000000000000000000, 0x2114010000000000021c006400000000,
    0x5c11433e012d61020063630019601f15, 0x2643301521c461c1e21446400000000,
    0x0, 0x0,
    0x0, 0x0,
    0x0]), -- 63
  (List.toArray [0x546400000000000000000000, 0x23f6300000000000e2b020200000000,
    0xf333d235f2e6104006364000400090f, 0x643101351f235e2e20210100000000,
    0x1f, 0x0,
    0x0, 0x0,
    0x0]), -- 64
  (List.toArray [0x240200000000000000000000, 0x42120100000000001a2f636400000000,
    0x434f470e6438046300020200471b1319, 0x63024a431c515623446400000000,
    0x453f, 0x0,
    0x0, 0x0,
    0x0]), -- 65
  (List.toArray [0x240200000000000000000000, 0x44516400000000002962636300000000,
    0x2a270623012d61020063630058284436, 0x2643264481e59122e13210100000000,
    0x62342, 0x0,
    0x0, 0x0,
    0x0]), -- 66
  (List.toArray [0x546400000000000000000000, 0x23536400000000006235636400000000,
    0x2d352c1b643804630002020011034e62, 0x63013301251d495d0c61426400000000,
    0x53605b64, 0x0,
    0x0, 0x0,
    0x0]), -- 67
  (List.toArray [0x416300000000000000000000, 0x63260200000000004a22006400000000,
    0x2d2f64485f2e61040063640043523304, 0x134013f534339613f426400000000,
    0x4c00004c48, 0x0,
    0x0, 0x0,
    0x0]), -- 68
  (List.toArray [0x546400000000000000000000, 0x42120100000000006235636400000000,
    0x284d49610764006300006400514d3426, 0x20001020c262c474a24230100000000,
    0x5a5a32033e0f, 0x0,
    0x0, 0x0,
    0x0]), -- 69
  (List.toArray [0x526400000000000000000000, 0x23f6300000000002f51020200000000,
    0x1c21171b643804630002020058244508, 0x630132643452411f2c5b216300000000,
    0x32a6200003a25, 0x0,
    0x0, 0x0,
    0x0]), -- 70
  (List.toArray [0x110100000000000000000000, 0x21140100000000005962020200000000,
    0x3e4f32465f2e610400636400030b0022, 0x61013001063e22375033440200000000,
    0x4a3c0e293262433a, 0x0,
    0x0, 0x0,
    0x0]), -- 71
  (List.toArray [0x0, 0x1264000000000000,
    0x28354d360b640000000000002f012a24, 0x640216124c3d4005006200020000,
    0x114470a2f64004745, 0x0,
    0x0, 0x0,
    0x0]), -- 72
  (List.toArray [0x0, 0x5301000000000000,
    0x4c113c080b6400000000000053613b41, 0x640235491d1a6016003401640000,
    0x63643623324a64002330, 0x0,
    0x0, 0x0,
    0x0]), -- 73
  (List.toArray [0x0, 0x1064000000000000,
    0x583111205c0100000000000063100426, 0x6301320141172644045f003464640000,
    0x6300641c5e134032624210, 0x0,
    0x0, 0x0,
    0x0]), -- 74
  (List.toArray [0x0, 0x5501000000000000,
    0x253e0a605a010000000000005011303c, 0x63013364541b32241918003464640000,
    0x460202013a453a4f33622957, 0x0,
    0x0, 0x0,
    0x0]), -- 75
  (List.toArray [0x0, 0x1064000000000000,
    0x2f2f32285102000000000000304e1527, 0x630133645531285e6357003101010000,
    0x1f040200002a40204e3362110f, 0x0,
    0x0, 0x0,
    0x0]), -- 76
  (List.toArray [0x0, 0x2263000000000000,
    0x2c14586314630000000000003c19094e, 0x163326150201f41003164010000,
    0x503e200063643c181c4a01002b1e, 0x0,
    0x0, 0x0,
    0x0]), -- 77
  (List.toArray [0x0, 0x5501000000000000,
    0x63504c6009640000000000003314303c, 0x63013201265229273e21006200020000,
    0x3100e4c6364003b3c353d32620f09, 0x0,
    0x0, 0x0,
    0x0]), -- 78
  (List.toArray [0x0, 0x4302000000000000,
    0x162c5d20096400000000000000615e17, 0x26433643748645a0d3e003401640000,
    0x22040e2d51630000532e5b353303283b, 0x0,
    0x0, 0x0,
    0x0]), -- 79
  (List.toArray [0x0, 0x5501000000000000,
    0x391f2a120b640000000000003b56613f, 0x26433641c141502045d003401640000,
    0x2a003e4d586300640357616333031b5c, 0x3d,
    0x0, 0x0,
    0x0]), -- 80
  (List.toArray [0x0, 0x5301000000000000,
    0x55391a335a010000000000002a113d41, 0x16315550c230d11003464640000,
    0x53002a07096300002c00300701002c0c, 0x1137,
    0x0, 0x0,
    0x0]), -- 81
  (List.toArray [0x0, 0x2263000000000000,
    0x5d2b21125a010000000000003b05074e, 0x26432010201555f092f003401640000,
    0x32004d55570202012b4e27203203203e, 0xe2b2f,
    0x0, 0x0,
    0x0]), -- 82
  (List.toArray [0x0, 0x2263000000000000,
    0x21132f590b6400000000000039024c4c, 0x26433645115240d4c21003464640000,
    0x762240f3a02010139131e2433033d5b, 0x2060a5a,
    0x0, 0x0,
    0x0]), -- 83
  (List.toArray [0x0, 0x0,
    0x474b3f63000000000000000000000000, 0x246208611946000000000000,
    0x61011a1151000100263d140e55014459, 0x634d4e484a,
    0x0, 0x0,
    0x0]), -- 84
  (List.toArray [0x0, 0x0,
    0x210c1401000000000000000000000000, 0x150702174d30000000000000,
    0x5564043b0a0001002025034b12641136, 0x1012a31215c,
    0x0, 0x0,
    0x0]), -- 85
  (List.toArray [0x0, 0x0,
    0x514c3f63000000000000000000000000, 0x5154224a545d000000000000,
    0x5b0139164b00640047080f3743020d16, 0x4006308132f46,
    0x0, 0x0,
    0x0]), -- 86
  (List.toArray [0x0, 0x0,
    0x520c1201000000000000000000000000, 0x363662175657000000000000,
    0x1964483c4f00640029092f3243023614, 0x1d02640148603c1c,
    0x0, 0x0,
    0x0]), -- 87
  (List.toArray [0x0, 0x0,
    0x1f0c1401000000000000000000000000, 0x4059494b4c4b000000000000,
    0x37631d041e000000424d5b045301642d, 0x646001006347521554,
    0x0, 0x0,
    0x0]), -- 88
  (List.toArray [0x0, 0x0,
    0x480b1201000000000000000000000000, 0x543d493f4a41000000000000,
    0x1764462e1e000100140103245301444c, 0x3364196201015750320e,
    0x0, 0x0,
    0x0]), -- 89
  (List.toArray [0x0, 0x0,
    0x64f3f63000000000000000000000000, 0x5f3a41250a09000000000000,
    0x764335c4a000100462e175d22633344, 0x392b64336464012f611b5c,
    0x0, 0x0,
    0x0]), -- 90
  (List.toArray [0x0, 0x0,
    0x614e3f63000000000000000000000000, 0x282660123257000000000000,
    0x32634b44050000005812551355011810, 0x3a4025001900000201314f59,
    0x0, 0x0,
    0x0]), -- 91
  (List.toArray [0x0, 0x0,
    0x14192602000000000000000000000000, 0x64190d1f4307000000000000,
    0x3a01514a5d0064006319121a22631f49, 0x3663075b0008040063320b2664,
    0x0, 0x0,
    0x0]), -- 92
  (List.toArray [0x0, 0x0,
    0x640e1201000000000000000000000000, 0x3011e410435000000000000,
    0x5e0262153b0000004e071e0d22633209, 0x254c14285f013c010063070a0e47,
    0x0, 0x0,
    0x0]), -- 93
  (List.toArray [0x0, 0x0,
    0x5091401000000000000000000000000, 0x4e054240633d000000000000,
    0x66432243b0064002f4f141822631203, 0x3f180c3b43540132646401332c1641,
    0x0, 0x0,
    0x0]), -- 94
  (List.toArray [0x0, 0x0,
    0x4f4c3f63000000000000000000000000, 0x515038205015000000000000,
    0x20022e2143000000174b593d1064393e, 0x144e043b12603a013f6201012d5b0f53,
    0x0, 0x0,
    0x0]), -- 95
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x5b0038611d000000435e2e5b00000863, 0xf59131a5260130015020000285d3321,
    0x63, 0x0,
    0x0]), -- 96
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x1600153b15000000181b243400000364, 0x4d0e0e1f162f4f002c6300002416502d,
    0x6464, 0x0,
    0x0]), -- 97
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x21003a08450000001504190900005d02, 0x3640590358301100446300005c440c64,
    0x400002, 0x0,
    0x0]), -- 98
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x6200091f350000000340422900000564, 0x510f061737005400486300005a454f4a,
    0x442c0164, 0x0,
    0x0]), -- 99
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x55003c062c000000193f602a00000564, 0x532610113e024c01220100004416133d,
    0x531f566464, 0x0,
    0x0]), -- 100
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x51005304090000005c3a440700005d02, 0x5c3e5b361a0f2a011c010000423e481a,
    0x611b0f5e0164, 0x0,
    0x0]), -- 101
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0xa0015310a0000000c1b603600000364, 0x2c01414f4a13050114010000093c5f36,
    0x5d453864570002, 0x0,
    0x0]), -- 102
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x500640e55000000500a460700005d02, 0x2b265b16241c15000d63000029610b43,
    0x7392c1724150063, 0x0,
    0x0]), -- 103
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x51002d385300000036624c5c00000863, 0x4e4221163c2d2000036300000932061e,
    0x112e0f540617000002, 0x0,
    0x0]), -- 104
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x1800485120000000274e173700000364, 0x61254d05023905643f0100004a4f2146,
    0x570b322a2e48344e0164, 0x0,
    0x0]), -- 105
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x100056371f0000000509460700005d02, 0x38555421206448644c01000001263923,
    0x49521102381c3256026464, 0x0,
    0x0]), -- 106
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x32003029440000003143512600000564, 0x5a0358560a1712644001000049113505,
    0x111c621a393d0d5a1e280002, 0x0,
    0x0]), -- 107
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x5e052c42571d4e006400000000000000,
    0x6456251c3a2235630c15370000, 0x0,
    0x0]), -- 108
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0xa5737230e4817000100000000000000,
    0x4f01544653141b4438334d080000, 0x0,
    0x0]), -- 109
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x306204f591c4e006400000000000000,
    0x4342640e52361a23100f4d594a0000, 0x0,
    0x0]), -- 110
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x593f06210e2339006300000000000000,
    0x216516342570a236261352b64520000, 0x0,
    0x0]), -- 111
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x263316000c4817000100000000000000,
    0x22c1e63025043454120591834000000, 0x51,
    0x0]), -- 112
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x5e055529102239006300000000000000,
    0x63351f01400f414a311c0520550a0000, 0x4950,
    0x0]), -- 113
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x113b624f496115000100000000000000,
    0x4a03015c3c2c5b0938411c23200000, 0x2b1a2a,
    0x0]), -- 114
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x541a465e57432c000200000000000000,
    0x20e5e635a2f6337192f541809630000, 0x4a056400,
    0x0]), -- 115
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x203a0a2f476115000100000000000000,
    0x24b48644a2e4e3734000c51214b0000, 0x242e272035,
    0x0]), -- 116
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x471d1f081e0250006400000000000000,
    0x634834024737500b26414a3c2b4f0000, 0x44194a374805,
    0x0]), -- 117
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x3e5a0e080e2239006300000000000000,
    0x173101016210015447442804110000, 0x3d41003b363b63,
    0x0]), -- 118
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x633f1413104617000100000000000000,
    0x6364030106310a43471a1d004b530000, 0xa4f214312586116,
    0x0]), -- 119
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x156400000000000000000000000000, 0x643152020f340a1511,
    0x0]), -- 120
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x2c6300000000000000000000000000, 0x630062163e2d04311930,
    0x0]), -- 121
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x500100000000000000000000000000, 0x160001241a1d252d613055,
    0x0]), -- 122
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x4e0100000000000000000000000000, 0x46270264303b2c055a2f3c44,
    0x0]), -- 123
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x390200000000000000000000000000, 0x4f0f5d630112265f4157084332,
    0x0]), -- 124
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x176400000000000000000000000000, 0x5e3755330064082a4f0504180b22,
    0x0]), -- 125
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x500100000000000000000000000000, 0x282f0a421f6300530c504b15362752,
    0x0]), -- 126
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x156400000000000000000000000000, 0x5748581060000001276443252a381e14,
    0x0]), -- 127
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x2c6300000000000000000000000000, 0x46133c0e0b1e02003b32546205126031,
    0x5]), -- 128
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x390200000000000000000000000000, 0x483a3c4b1c0700641358355e43414532,
    0x5e3c]), -- 129
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x156400000000000000000000000000, 0x175b152b53336301024a284436371e14,
    0x5e2b4e]), -- 130
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x176400000000000000000000000000, 0x662421f194c0200091a33004644221e,
    0x3070400]), -- 131
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x6464000000]), -- 132
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x630063000000]), -- 133
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x2630164000000]), -- 134
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x6363000101000000]), -- 135
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x636462000101000000]), -- 136
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x1a003536026463000000]), -- 137
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x4c2d630063000101000000]), -- 138
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x104034232222026464000000]), -- 139
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x10612362464444006401000000]), -- 140
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x17364f3659633136000163000000]), -- 141
  (List.toArray [0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x0, 0x0,
    0x5c2e332a290f02342f006402000000]) -- 142
]

private def packedByte (words : Array ℕ) (j : Fin 143) : ℕ :=
  let word := words[j.val / 16]!
  (word >>> (8 * (j.val % 16))) % 256

private def lowerResidue (words : Array ℕ) (i j : Fin 143) : ℕ :=
  if i = j then 1 else if j < i then packedByte words j else 0

private def upperResidue (words : Array ℕ) (i j : Fin 143) : ℕ :=
  if i ≤ j then packedByte words i else 0

private def lowerFactor : Matrix (Fin 143) (Fin 143) (ZMod 101) := fun i j =>
  (lowerResidue lowerRows[i.val]! i j : ZMod 101)

private def upperFactor : Matrix (Fin 143) (Fin 143) (ZMod 101) := fun i j =>
  (upperResidue upperColumns[j.val]! i j : ZMod 101)

-- Sum the byte products in ℕ and reduce modulo 101 once per entry.
private def factorProductNat (i j : Fin 143) : ℕ :=
  let lower := lowerRows[i.val]!
  let upper := upperColumns[j.val]!
  ∑ k : Fin 143, lowerResidue lower i k * upperResidue upper k j

private theorem factorProductCast (i j : Fin 143) :
    (factorProductNat i j : ZMod 101) = (lowerFactor * upperFactor) i j := by
  simp only [factorProductNat, Nat.cast_sum, Nat.cast_mul, Matrix.mul_apply,
    lowerFactor, upperFactor]

private def FactorRow (i : ℕ) : Prop :=
  let row := Fin.ofNat 143 i
  upperFactor row row ≠ 0 ∧
    ∀ j : Fin 143, (lowerFactor * upperFactor) row j = minorMod row j

private def FactorColumns (i limit : ℕ) : Prop :=
  ∀ j : Fin 143, j.val < limit →
    (factorProductNat (Fin.ofNat 143 i) j : ZMod 101) = minorMod (Fin.ofNat 143 i) j

private def FactorBlock (i first width : ℕ) : Prop :=
  ∀ offset : Fin width,
    let row := Fin.ofNat 143 i
    let col := Fin.ofNat 143 (first + offset.val)
    (factorProductNat row col : ZMod 101) = minorMod row col

private theorem factorColumnsEmpty (i : ℕ) : FactorColumns i 0 := by
  intro j h
  exact (Nat.not_lt_zero j.val h).elim

private theorem factorColumnsStep {i : ℕ} (first width : ℕ)
    (earlier : FactorColumns i first) (block : FactorBlock i first width) :
    FactorColumns i (first + width) := by
  intro j hj
  by_cases h : j.val < first
  · exact earlier j h
  · let offset : Fin width := ⟨j.val - first, by omega⟩
    have hVal : first + (j.val - first) = j.val := by omega
    have hIndex : Fin.ofNat 143 (first + offset.val) = j := by
      apply Fin.ext
      change (first + (j.val - first)) % 143 = j.val
      rw [hVal, Nat.mod_eq_of_lt j.isLt]
    have hEntry := block offset
    change (factorProductNat (Fin.ofNat 143 i) (Fin.ofNat 143 (first + offset.val)) :
      ZMod 101) = minorMod (Fin.ofNat 143 i) (Fin.ofNat 143 (first + offset.val)) at hEntry
    simpa only [hIndex] using hEntry

private theorem factorRowFromColumns {i : ℕ}
    (diagonal : upperFactor (Fin.ofNat 143 i) (Fin.ofNat 143 i) ≠ 0)
    (columns : FactorColumns i 143) : FactorRow i := by
  refine ⟨diagonal, ?_⟩
  intro j
  simpa only [factorProductCast] using columns j j.isLt

-- Each block checks up to eight consecutive product entries.
-- Each row also checks its own upper diagonal.
private theorem factorRow000 : FactorRow 0 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 0

private theorem factorRow001 : FactorRow 1 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 1

private theorem factorRow002 : FactorRow 2 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 2

private theorem factorRow003 : FactorRow 3 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 3

private theorem factorRow004 : FactorRow 4 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 4

private theorem factorRow005 : FactorRow 5 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 5

private theorem factorRow006 : FactorRow 6 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 6

private theorem factorRow007 : FactorRow 7 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 7

private theorem factorRow008 : FactorRow 8 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 8

private theorem factorRow009 : FactorRow 9 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 9

private theorem factorRow010 : FactorRow 10 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 10

private theorem factorRow011 : FactorRow 11 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 11

private theorem factorRow012 : FactorRow 12 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 12

private theorem factorRow013 : FactorRow 13 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 13

private theorem factorRow014 : FactorRow 14 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 14

private theorem factorRow015 : FactorRow 15 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 15

private theorem factorRow016 : FactorRow 16 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 16

private theorem factorRow017 : FactorRow 17 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 17

private theorem factorRow018 : FactorRow 18 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 18

private theorem factorRow019 : FactorRow 19 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 19

private theorem factorRow020 : FactorRow 20 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 20

private theorem factorRow021 : FactorRow 21 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 21

private theorem factorRow022 : FactorRow 22 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 22

private theorem factorRow023 : FactorRow 23 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 23

private theorem factorRow024 : FactorRow 24 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 24

private theorem factorRow025 : FactorRow 25 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 25

private theorem factorRow026 : FactorRow 26 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 26

private theorem factorRow027 : FactorRow 27 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 27

private theorem factorRow028 : FactorRow 28 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 28

private theorem factorRow029 : FactorRow 29 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 29

private theorem factorRow030 : FactorRow 30 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 30

private theorem factorRow031 : FactorRow 31 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 31

private theorem factorRow032 : FactorRow 32 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 32

private theorem factorRow033 : FactorRow 33 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 33

private theorem factorRow034 : FactorRow 34 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 34

private theorem factorRow035 : FactorRow 35 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 35

private theorem factorRow036 : FactorRow 36 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 36

private theorem factorRow037 : FactorRow 37 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 37

private theorem factorRow038 : FactorRow 38 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 38

private theorem factorRow039 : FactorRow 39 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 39

private theorem factorRow040 : FactorRow 40 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 40

private theorem factorRow041 : FactorRow 41 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 41

private theorem factorRow042 : FactorRow 42 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 42

private theorem factorRow043 : FactorRow 43 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 43

private theorem factorRow044 : FactorRow 44 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 44

private theorem factorRow045 : FactorRow 45 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 45

private theorem factorRow046 : FactorRow 46 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 46

private theorem factorRow047 : FactorRow 47 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 47

private theorem factorRow048 : FactorRow 48 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 48

private theorem factorRow049 : FactorRow 49 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 49

private theorem factorRow050 : FactorRow 50 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 50

private theorem factorRow051 : FactorRow 51 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 51

private theorem factorRow052 : FactorRow 52 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 52

private theorem factorRow053 : FactorRow 53 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 53

private theorem factorRow054 : FactorRow 54 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 54

private theorem factorRow055 : FactorRow 55 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 55

private theorem factorRow056 : FactorRow 56 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 56

private theorem factorRow057 : FactorRow 57 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 57

private theorem factorRow058 : FactorRow 58 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 58

private theorem factorRow059 : FactorRow 59 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 59

private theorem factorRow060 : FactorRow 60 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 60

private theorem factorRow061 : FactorRow 61 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 61

private theorem factorRow062 : FactorRow 62 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 62

private theorem factorRow063 : FactorRow 63 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 63

private theorem factorRow064 : FactorRow 64 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 64

private theorem factorRow065 : FactorRow 65 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 65

private theorem factorRow066 : FactorRow 66 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 66

private theorem factorRow067 : FactorRow 67 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 67

private theorem factorRow068 : FactorRow 68 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 68

private theorem factorRow069 : FactorRow 69 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 69

private theorem factorRow070 : FactorRow 70 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 70

private theorem factorRow071 : FactorRow 71 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 71

private theorem factorRow072 : FactorRow 72 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 72

private theorem factorRow073 : FactorRow 73 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 73

private theorem factorRow074 : FactorRow 74 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 74

private theorem factorRow075 : FactorRow 75 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 75

private theorem factorRow076 : FactorRow 76 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 76

private theorem factorRow077 : FactorRow 77 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 77

private theorem factorRow078 : FactorRow 78 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 78

private theorem factorRow079 : FactorRow 79 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 79

private theorem factorRow080 : FactorRow 80 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 80

private theorem factorRow081 : FactorRow 81 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 81

private theorem factorRow082 : FactorRow 82 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 82

private theorem factorRow083 : FactorRow 83 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 83

private theorem factorRow084 : FactorRow 84 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 84

private theorem factorRow085 : FactorRow 85 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 85

private theorem factorRow086 : FactorRow 86 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 86

private theorem factorRow087 : FactorRow 87 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 87

private theorem factorRow088 : FactorRow 88 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 88

private theorem factorRow089 : FactorRow 89 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 89

private theorem factorRow090 : FactorRow 90 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 90

private theorem factorRow091 : FactorRow 91 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 91

private theorem factorRow092 : FactorRow 92 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 92

private theorem factorRow093 : FactorRow 93 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 93

private theorem factorRow094 : FactorRow 94 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 94

private theorem factorRow095 : FactorRow 95 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 95

private theorem factorRow096 : FactorRow 96 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 96

private theorem factorRow097 : FactorRow 97 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 97

private theorem factorRow098 : FactorRow 98 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 98

private theorem factorRow099 : FactorRow 99 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 99

private theorem factorRow100 : FactorRow 100 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 100

private theorem factorRow101 : FactorRow 101 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 101

private theorem factorRow102 : FactorRow 102 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 102

private theorem factorRow103 : FactorRow 103 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 103

private theorem factorRow104 : FactorRow 104 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 104

private theorem factorRow105 : FactorRow 105 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 105

private theorem factorRow106 : FactorRow 106 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 106

private theorem factorRow107 : FactorRow 107 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 107

private theorem factorRow108 : FactorRow 108 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 108

private theorem factorRow109 : FactorRow 109 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 109

private theorem factorRow110 : FactorRow 110 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 110

private theorem factorRow111 : FactorRow 111 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 111

private theorem factorRow112 : FactorRow 112 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 112

private theorem factorRow113 : FactorRow 113 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 113

private theorem factorRow114 : FactorRow 114 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 114

private theorem factorRow115 : FactorRow 115 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 115

private theorem factorRow116 : FactorRow 116 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 116

private theorem factorRow117 : FactorRow 117 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 117

private theorem factorRow118 : FactorRow 118 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 118

private theorem factorRow119 : FactorRow 119 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 119

private theorem factorRow120 : FactorRow 120 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 120

private theorem factorRow121 : FactorRow 121 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 121

private theorem factorRow122 : FactorRow 122 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 122

private theorem factorRow123 : FactorRow 123 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 123

private theorem factorRow124 : FactorRow 124 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 124

private theorem factorRow125 : FactorRow 125 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 125

private theorem factorRow126 : FactorRow 126 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 126

private theorem factorRow127 : FactorRow 127 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 127

private theorem factorRow128 : FactorRow 128 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 128

private theorem factorRow129 : FactorRow 129 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 129

private theorem factorRow130 : FactorRow 130 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 130

private theorem factorRow131 : FactorRow 131 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 131

private theorem factorRow132 : FactorRow 132 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 132

private theorem factorRow133 : FactorRow 133 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 133

private theorem factorRow134 : FactorRow 134 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 134

private theorem factorRow135 : FactorRow 135 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 135

private theorem factorRow136 : FactorRow 136 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 136

private theorem factorRow137 : FactorRow 137 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 137

private theorem factorRow138 : FactorRow 138 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 138

private theorem factorRow139 : FactorRow 139 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 139

private theorem factorRow140 : FactorRow 140 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 140

private theorem factorRow141 : FactorRow 141 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 141

private theorem factorRow142 : FactorRow 142 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 128 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 120 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 112 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 104 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 96 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 88 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 80 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 72 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 64 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 56 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 48 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 40 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 32 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 24 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 16 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 8 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  refine factorColumnsStep 0 8 ?_ (by
    unfold FactorBlock
    decide +kernel)
  exact factorColumnsEmpty 142

private theorem factorRowsStep (n : ℕ)
    (earlier : ∀ i < n, FactorRow i) (last : FactorRow n) :
    ∀ i < n + 1, FactorRow i := by
  intro i hi
  by_cases h : i < n
  · exact earlier i h
  · have hEq : i = n := by omega
    rw [hEq]
    exact last

private theorem allFactorRows : ∀ i < 143, FactorRow i := by
  refine factorRowsStep 142 ?_ factorRow142
  refine factorRowsStep 141 ?_ factorRow141
  refine factorRowsStep 140 ?_ factorRow140
  refine factorRowsStep 139 ?_ factorRow139
  refine factorRowsStep 138 ?_ factorRow138
  refine factorRowsStep 137 ?_ factorRow137
  refine factorRowsStep 136 ?_ factorRow136
  refine factorRowsStep 135 ?_ factorRow135
  refine factorRowsStep 134 ?_ factorRow134
  refine factorRowsStep 133 ?_ factorRow133
  refine factorRowsStep 132 ?_ factorRow132
  refine factorRowsStep 131 ?_ factorRow131
  refine factorRowsStep 130 ?_ factorRow130
  refine factorRowsStep 129 ?_ factorRow129
  refine factorRowsStep 128 ?_ factorRow128
  refine factorRowsStep 127 ?_ factorRow127
  refine factorRowsStep 126 ?_ factorRow126
  refine factorRowsStep 125 ?_ factorRow125
  refine factorRowsStep 124 ?_ factorRow124
  refine factorRowsStep 123 ?_ factorRow123
  refine factorRowsStep 122 ?_ factorRow122
  refine factorRowsStep 121 ?_ factorRow121
  refine factorRowsStep 120 ?_ factorRow120
  refine factorRowsStep 119 ?_ factorRow119
  refine factorRowsStep 118 ?_ factorRow118
  refine factorRowsStep 117 ?_ factorRow117
  refine factorRowsStep 116 ?_ factorRow116
  refine factorRowsStep 115 ?_ factorRow115
  refine factorRowsStep 114 ?_ factorRow114
  refine factorRowsStep 113 ?_ factorRow113
  refine factorRowsStep 112 ?_ factorRow112
  refine factorRowsStep 111 ?_ factorRow111
  refine factorRowsStep 110 ?_ factorRow110
  refine factorRowsStep 109 ?_ factorRow109
  refine factorRowsStep 108 ?_ factorRow108
  refine factorRowsStep 107 ?_ factorRow107
  refine factorRowsStep 106 ?_ factorRow106
  refine factorRowsStep 105 ?_ factorRow105
  refine factorRowsStep 104 ?_ factorRow104
  refine factorRowsStep 103 ?_ factorRow103
  refine factorRowsStep 102 ?_ factorRow102
  refine factorRowsStep 101 ?_ factorRow101
  refine factorRowsStep 100 ?_ factorRow100
  refine factorRowsStep 99 ?_ factorRow099
  refine factorRowsStep 98 ?_ factorRow098
  refine factorRowsStep 97 ?_ factorRow097
  refine factorRowsStep 96 ?_ factorRow096
  refine factorRowsStep 95 ?_ factorRow095
  refine factorRowsStep 94 ?_ factorRow094
  refine factorRowsStep 93 ?_ factorRow093
  refine factorRowsStep 92 ?_ factorRow092
  refine factorRowsStep 91 ?_ factorRow091
  refine factorRowsStep 90 ?_ factorRow090
  refine factorRowsStep 89 ?_ factorRow089
  refine factorRowsStep 88 ?_ factorRow088
  refine factorRowsStep 87 ?_ factorRow087
  refine factorRowsStep 86 ?_ factorRow086
  refine factorRowsStep 85 ?_ factorRow085
  refine factorRowsStep 84 ?_ factorRow084
  refine factorRowsStep 83 ?_ factorRow083
  refine factorRowsStep 82 ?_ factorRow082
  refine factorRowsStep 81 ?_ factorRow081
  refine factorRowsStep 80 ?_ factorRow080
  refine factorRowsStep 79 ?_ factorRow079
  refine factorRowsStep 78 ?_ factorRow078
  refine factorRowsStep 77 ?_ factorRow077
  refine factorRowsStep 76 ?_ factorRow076
  refine factorRowsStep 75 ?_ factorRow075
  refine factorRowsStep 74 ?_ factorRow074
  refine factorRowsStep 73 ?_ factorRow073
  refine factorRowsStep 72 ?_ factorRow072
  refine factorRowsStep 71 ?_ factorRow071
  refine factorRowsStep 70 ?_ factorRow070
  refine factorRowsStep 69 ?_ factorRow069
  refine factorRowsStep 68 ?_ factorRow068
  refine factorRowsStep 67 ?_ factorRow067
  refine factorRowsStep 66 ?_ factorRow066
  refine factorRowsStep 65 ?_ factorRow065
  refine factorRowsStep 64 ?_ factorRow064
  refine factorRowsStep 63 ?_ factorRow063
  refine factorRowsStep 62 ?_ factorRow062
  refine factorRowsStep 61 ?_ factorRow061
  refine factorRowsStep 60 ?_ factorRow060
  refine factorRowsStep 59 ?_ factorRow059
  refine factorRowsStep 58 ?_ factorRow058
  refine factorRowsStep 57 ?_ factorRow057
  refine factorRowsStep 56 ?_ factorRow056
  refine factorRowsStep 55 ?_ factorRow055
  refine factorRowsStep 54 ?_ factorRow054
  refine factorRowsStep 53 ?_ factorRow053
  refine factorRowsStep 52 ?_ factorRow052
  refine factorRowsStep 51 ?_ factorRow051
  refine factorRowsStep 50 ?_ factorRow050
  refine factorRowsStep 49 ?_ factorRow049
  refine factorRowsStep 48 ?_ factorRow048
  refine factorRowsStep 47 ?_ factorRow047
  refine factorRowsStep 46 ?_ factorRow046
  refine factorRowsStep 45 ?_ factorRow045
  refine factorRowsStep 44 ?_ factorRow044
  refine factorRowsStep 43 ?_ factorRow043
  refine factorRowsStep 42 ?_ factorRow042
  refine factorRowsStep 41 ?_ factorRow041
  refine factorRowsStep 40 ?_ factorRow040
  refine factorRowsStep 39 ?_ factorRow039
  refine factorRowsStep 38 ?_ factorRow038
  refine factorRowsStep 37 ?_ factorRow037
  refine factorRowsStep 36 ?_ factorRow036
  refine factorRowsStep 35 ?_ factorRow035
  refine factorRowsStep 34 ?_ factorRow034
  refine factorRowsStep 33 ?_ factorRow033
  refine factorRowsStep 32 ?_ factorRow032
  refine factorRowsStep 31 ?_ factorRow031
  refine factorRowsStep 30 ?_ factorRow030
  refine factorRowsStep 29 ?_ factorRow029
  refine factorRowsStep 28 ?_ factorRow028
  refine factorRowsStep 27 ?_ factorRow027
  refine factorRowsStep 26 ?_ factorRow026
  refine factorRowsStep 25 ?_ factorRow025
  refine factorRowsStep 24 ?_ factorRow024
  refine factorRowsStep 23 ?_ factorRow023
  refine factorRowsStep 22 ?_ factorRow022
  refine factorRowsStep 21 ?_ factorRow021
  refine factorRowsStep 20 ?_ factorRow020
  refine factorRowsStep 19 ?_ factorRow019
  refine factorRowsStep 18 ?_ factorRow018
  refine factorRowsStep 17 ?_ factorRow017
  refine factorRowsStep 16 ?_ factorRow016
  refine factorRowsStep 15 ?_ factorRow015
  refine factorRowsStep 14 ?_ factorRow014
  refine factorRowsStep 13 ?_ factorRow013
  refine factorRowsStep 12 ?_ factorRow012
  refine factorRowsStep 11 ?_ factorRow011
  refine factorRowsStep 10 ?_ factorRow010
  refine factorRowsStep 9 ?_ factorRow009
  refine factorRowsStep 8 ?_ factorRow008
  refine factorRowsStep 7 ?_ factorRow007
  refine factorRowsStep 6 ?_ factorRow006
  refine factorRowsStep 5 ?_ factorRow005
  refine factorRowsStep 4 ?_ factorRow004
  refine factorRowsStep 3 ?_ factorRow003
  refine factorRowsStep 2 ?_ factorRow002
  refine factorRowsStep 1 ?_ factorRow001
  refine factorRowsStep 0 ?_ factorRow000
  intro i hi
  omega

private theorem minorModDeterminantNonzero : minorMod.det ≠ 0 := by
  have checked (i : Fin 143) :
      upperFactor i i ≠ 0 ∧
        ∀ j : Fin 143, (lowerFactor * upperFactor) i j = minorMod i j := by
    have hIndex : Fin.ofNat 143 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have h := allFactorRows i.val i.isLt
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

private theorem minorDeterminantNonzero : minor.det ≠ 0 := by
  intro h
  apply minorModDeterminantNonzero
  change ((Int.castRingHom (ZMod 101)).mapMatrix minor).det = _
  rw [← RingHom.map_det, h, map_zero]

private theorem minorDeterminantNonzeroReal :
    (minor.map (Int.castRingHom ℝ)).det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix minor).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr minorDeterminantNonzero

private def realTangent : RealMat 12 := fun i j => (tangent i j : ℝ)

private theorem realTangentFirstOrder : firstOrder matrix realTangent = 0 := by
  funext i j
  have h := congrArg embedding (tangentIdentities i j)
  rw [map_sum, map_zero] at h
  simpa [firstOrder, realTangent, matrix, embedding_star] using h

private theorem realTangentLast : realTangent 12 12 = -2 := by
  have h : tangent 12 12 = -2 := by decide
  simp [realTangent,h]

private theorem tangentSpan (detNonzero : (minor.map (Int.castRingHom ℝ)).det ≠ 0)
    (S : RealMat 12) (hs : firstOrder matrix S = 0)
    (rowZero : ∀ k, S 0 k = 0) (colZero : ∀ r, S r 0 = 0) :
    ∃ c : ℝ, S = c • realTangent := by
  let c : ℝ := S 12 12 / (-2)
  let T : RealMat 12 := S - c • realTangent
  have Trow j : T 0 j = 0 := by simp [T,realTangent,rowZero,dephasedTangent.1]
  have Tcol i : T i 0 = 0 := by simp [T,realTangent,colZero,dephasedTangent.2]
  have Tlast : T 12 12 = 0 := by simp [T,c,realTangentLast]; ring
  have firstOrderT :
      firstOrder matrix T = firstOrder matrix S - c • firstOrder matrix realTangent := by
    funext i j
    simp only [firstOrder, T, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hz : firstOrder matrix T = 0 := by simp [firstOrderT,hs,realTangentFirstOrder]
  have Tzero := tangentWithLastZero detNonzero T hz Trow Tcol Tlast
  exact ⟨c, sub_eq_zero.mp Tzero⟩

private theorem secondOrderScale (c : ℝ) (S : RealMat 12) :
    secondOrder matrix (c • S) = (c^2) • secondOrder matrix S := by
  funext i j
  simp only [secondOrder, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private theorem isolated_of_det (detNonzero : (minor.map (Int.castRingHom ℝ)).det ≠ 0) :
    IsIsolated (n := 12) matrix := by
  by_contra h
  obtain ⟨R,Rne,Rrow,Rcol,RL,RQ⟩ :=
    tangentWithVanishingObstruction matrix matrixDephased h witnessWeight witnessWeightKillsFirstOrder
  obtain ⟨c,rc⟩ := tangentSpan detNonzero R RL Rrow Rcol
  have cne : c ≠ 0 := by
    intro hzero
    apply Rne
    simp [rc,hzero]
  rw [rc, secondOrderScale, map_smul, smul_eq_mul] at RQ
  have Rtte : witnessWeight (secondOrder matrix realTangent) = -4368 := weightOnSecondOrder
  rw [Rtte] at RQ
  exact (mul_ne_zero (pow_ne_zero 2 cne) (by norm_num)) RQ

theorem result : claim :=
  ⟨12, matrix, matrixDephased, positiveDefect, isolated_of_det minorDeterminantNonzeroReal⟩

end HallNicoaraIsolatedDefect
