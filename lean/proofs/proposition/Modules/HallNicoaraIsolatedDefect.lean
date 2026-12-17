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
private theorem factorRow000Cols000 : FactorBlock 0 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols008 : FactorBlock 0 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols016 : FactorBlock 0 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols024 : FactorBlock 0 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols032 : FactorBlock 0 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols040 : FactorBlock 0 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols048 : FactorBlock 0 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols056 : FactorBlock 0 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols064 : FactorBlock 0 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols072 : FactorBlock 0 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols080 : FactorBlock 0 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols088 : FactorBlock 0 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols096 : FactorBlock 0 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols104 : FactorBlock 0 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols112 : FactorBlock 0 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols120 : FactorBlock 0 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols128 : FactorBlock 0 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000Cols136 : FactorBlock 0 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow000 : FactorRow 0 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow000Cols136
  refine factorColumnsStep 128 8 ?_ factorRow000Cols128
  refine factorColumnsStep 120 8 ?_ factorRow000Cols120
  refine factorColumnsStep 112 8 ?_ factorRow000Cols112
  refine factorColumnsStep 104 8 ?_ factorRow000Cols104
  refine factorColumnsStep 96 8 ?_ factorRow000Cols096
  refine factorColumnsStep 88 8 ?_ factorRow000Cols088
  refine factorColumnsStep 80 8 ?_ factorRow000Cols080
  refine factorColumnsStep 72 8 ?_ factorRow000Cols072
  refine factorColumnsStep 64 8 ?_ factorRow000Cols064
  refine factorColumnsStep 56 8 ?_ factorRow000Cols056
  refine factorColumnsStep 48 8 ?_ factorRow000Cols048
  refine factorColumnsStep 40 8 ?_ factorRow000Cols040
  refine factorColumnsStep 32 8 ?_ factorRow000Cols032
  refine factorColumnsStep 24 8 ?_ factorRow000Cols024
  refine factorColumnsStep 16 8 ?_ factorRow000Cols016
  refine factorColumnsStep 8 8 ?_ factorRow000Cols008
  refine factorColumnsStep 0 8 ?_ factorRow000Cols000
  exact factorColumnsEmpty 0

private theorem factorRow001Cols000 : FactorBlock 1 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols008 : FactorBlock 1 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols016 : FactorBlock 1 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols024 : FactorBlock 1 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols032 : FactorBlock 1 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols040 : FactorBlock 1 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols048 : FactorBlock 1 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols056 : FactorBlock 1 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols064 : FactorBlock 1 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols072 : FactorBlock 1 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols080 : FactorBlock 1 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols088 : FactorBlock 1 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols096 : FactorBlock 1 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols104 : FactorBlock 1 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols112 : FactorBlock 1 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols120 : FactorBlock 1 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols128 : FactorBlock 1 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001Cols136 : FactorBlock 1 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow001 : FactorRow 1 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow001Cols136
  refine factorColumnsStep 128 8 ?_ factorRow001Cols128
  refine factorColumnsStep 120 8 ?_ factorRow001Cols120
  refine factorColumnsStep 112 8 ?_ factorRow001Cols112
  refine factorColumnsStep 104 8 ?_ factorRow001Cols104
  refine factorColumnsStep 96 8 ?_ factorRow001Cols096
  refine factorColumnsStep 88 8 ?_ factorRow001Cols088
  refine factorColumnsStep 80 8 ?_ factorRow001Cols080
  refine factorColumnsStep 72 8 ?_ factorRow001Cols072
  refine factorColumnsStep 64 8 ?_ factorRow001Cols064
  refine factorColumnsStep 56 8 ?_ factorRow001Cols056
  refine factorColumnsStep 48 8 ?_ factorRow001Cols048
  refine factorColumnsStep 40 8 ?_ factorRow001Cols040
  refine factorColumnsStep 32 8 ?_ factorRow001Cols032
  refine factorColumnsStep 24 8 ?_ factorRow001Cols024
  refine factorColumnsStep 16 8 ?_ factorRow001Cols016
  refine factorColumnsStep 8 8 ?_ factorRow001Cols008
  refine factorColumnsStep 0 8 ?_ factorRow001Cols000
  exact factorColumnsEmpty 1

private theorem factorRow002Cols000 : FactorBlock 2 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols008 : FactorBlock 2 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols016 : FactorBlock 2 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols024 : FactorBlock 2 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols032 : FactorBlock 2 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols040 : FactorBlock 2 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols048 : FactorBlock 2 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols056 : FactorBlock 2 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols064 : FactorBlock 2 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols072 : FactorBlock 2 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols080 : FactorBlock 2 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols088 : FactorBlock 2 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols096 : FactorBlock 2 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols104 : FactorBlock 2 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols112 : FactorBlock 2 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols120 : FactorBlock 2 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols128 : FactorBlock 2 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002Cols136 : FactorBlock 2 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow002 : FactorRow 2 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow002Cols136
  refine factorColumnsStep 128 8 ?_ factorRow002Cols128
  refine factorColumnsStep 120 8 ?_ factorRow002Cols120
  refine factorColumnsStep 112 8 ?_ factorRow002Cols112
  refine factorColumnsStep 104 8 ?_ factorRow002Cols104
  refine factorColumnsStep 96 8 ?_ factorRow002Cols096
  refine factorColumnsStep 88 8 ?_ factorRow002Cols088
  refine factorColumnsStep 80 8 ?_ factorRow002Cols080
  refine factorColumnsStep 72 8 ?_ factorRow002Cols072
  refine factorColumnsStep 64 8 ?_ factorRow002Cols064
  refine factorColumnsStep 56 8 ?_ factorRow002Cols056
  refine factorColumnsStep 48 8 ?_ factorRow002Cols048
  refine factorColumnsStep 40 8 ?_ factorRow002Cols040
  refine factorColumnsStep 32 8 ?_ factorRow002Cols032
  refine factorColumnsStep 24 8 ?_ factorRow002Cols024
  refine factorColumnsStep 16 8 ?_ factorRow002Cols016
  refine factorColumnsStep 8 8 ?_ factorRow002Cols008
  refine factorColumnsStep 0 8 ?_ factorRow002Cols000
  exact factorColumnsEmpty 2

private theorem factorRow003Cols000 : FactorBlock 3 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols008 : FactorBlock 3 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols016 : FactorBlock 3 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols024 : FactorBlock 3 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols032 : FactorBlock 3 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols040 : FactorBlock 3 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols048 : FactorBlock 3 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols056 : FactorBlock 3 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols064 : FactorBlock 3 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols072 : FactorBlock 3 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols080 : FactorBlock 3 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols088 : FactorBlock 3 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols096 : FactorBlock 3 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols104 : FactorBlock 3 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols112 : FactorBlock 3 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols120 : FactorBlock 3 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols128 : FactorBlock 3 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003Cols136 : FactorBlock 3 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow003 : FactorRow 3 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow003Cols136
  refine factorColumnsStep 128 8 ?_ factorRow003Cols128
  refine factorColumnsStep 120 8 ?_ factorRow003Cols120
  refine factorColumnsStep 112 8 ?_ factorRow003Cols112
  refine factorColumnsStep 104 8 ?_ factorRow003Cols104
  refine factorColumnsStep 96 8 ?_ factorRow003Cols096
  refine factorColumnsStep 88 8 ?_ factorRow003Cols088
  refine factorColumnsStep 80 8 ?_ factorRow003Cols080
  refine factorColumnsStep 72 8 ?_ factorRow003Cols072
  refine factorColumnsStep 64 8 ?_ factorRow003Cols064
  refine factorColumnsStep 56 8 ?_ factorRow003Cols056
  refine factorColumnsStep 48 8 ?_ factorRow003Cols048
  refine factorColumnsStep 40 8 ?_ factorRow003Cols040
  refine factorColumnsStep 32 8 ?_ factorRow003Cols032
  refine factorColumnsStep 24 8 ?_ factorRow003Cols024
  refine factorColumnsStep 16 8 ?_ factorRow003Cols016
  refine factorColumnsStep 8 8 ?_ factorRow003Cols008
  refine factorColumnsStep 0 8 ?_ factorRow003Cols000
  exact factorColumnsEmpty 3

private theorem factorRow004Cols000 : FactorBlock 4 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols008 : FactorBlock 4 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols016 : FactorBlock 4 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols024 : FactorBlock 4 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols032 : FactorBlock 4 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols040 : FactorBlock 4 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols048 : FactorBlock 4 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols056 : FactorBlock 4 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols064 : FactorBlock 4 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols072 : FactorBlock 4 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols080 : FactorBlock 4 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols088 : FactorBlock 4 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols096 : FactorBlock 4 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols104 : FactorBlock 4 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols112 : FactorBlock 4 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols120 : FactorBlock 4 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols128 : FactorBlock 4 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004Cols136 : FactorBlock 4 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow004 : FactorRow 4 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow004Cols136
  refine factorColumnsStep 128 8 ?_ factorRow004Cols128
  refine factorColumnsStep 120 8 ?_ factorRow004Cols120
  refine factorColumnsStep 112 8 ?_ factorRow004Cols112
  refine factorColumnsStep 104 8 ?_ factorRow004Cols104
  refine factorColumnsStep 96 8 ?_ factorRow004Cols096
  refine factorColumnsStep 88 8 ?_ factorRow004Cols088
  refine factorColumnsStep 80 8 ?_ factorRow004Cols080
  refine factorColumnsStep 72 8 ?_ factorRow004Cols072
  refine factorColumnsStep 64 8 ?_ factorRow004Cols064
  refine factorColumnsStep 56 8 ?_ factorRow004Cols056
  refine factorColumnsStep 48 8 ?_ factorRow004Cols048
  refine factorColumnsStep 40 8 ?_ factorRow004Cols040
  refine factorColumnsStep 32 8 ?_ factorRow004Cols032
  refine factorColumnsStep 24 8 ?_ factorRow004Cols024
  refine factorColumnsStep 16 8 ?_ factorRow004Cols016
  refine factorColumnsStep 8 8 ?_ factorRow004Cols008
  refine factorColumnsStep 0 8 ?_ factorRow004Cols000
  exact factorColumnsEmpty 4

private theorem factorRow005Cols000 : FactorBlock 5 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols008 : FactorBlock 5 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols016 : FactorBlock 5 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols024 : FactorBlock 5 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols032 : FactorBlock 5 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols040 : FactorBlock 5 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols048 : FactorBlock 5 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols056 : FactorBlock 5 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols064 : FactorBlock 5 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols072 : FactorBlock 5 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols080 : FactorBlock 5 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols088 : FactorBlock 5 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols096 : FactorBlock 5 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols104 : FactorBlock 5 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols112 : FactorBlock 5 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols120 : FactorBlock 5 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols128 : FactorBlock 5 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005Cols136 : FactorBlock 5 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow005 : FactorRow 5 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow005Cols136
  refine factorColumnsStep 128 8 ?_ factorRow005Cols128
  refine factorColumnsStep 120 8 ?_ factorRow005Cols120
  refine factorColumnsStep 112 8 ?_ factorRow005Cols112
  refine factorColumnsStep 104 8 ?_ factorRow005Cols104
  refine factorColumnsStep 96 8 ?_ factorRow005Cols096
  refine factorColumnsStep 88 8 ?_ factorRow005Cols088
  refine factorColumnsStep 80 8 ?_ factorRow005Cols080
  refine factorColumnsStep 72 8 ?_ factorRow005Cols072
  refine factorColumnsStep 64 8 ?_ factorRow005Cols064
  refine factorColumnsStep 56 8 ?_ factorRow005Cols056
  refine factorColumnsStep 48 8 ?_ factorRow005Cols048
  refine factorColumnsStep 40 8 ?_ factorRow005Cols040
  refine factorColumnsStep 32 8 ?_ factorRow005Cols032
  refine factorColumnsStep 24 8 ?_ factorRow005Cols024
  refine factorColumnsStep 16 8 ?_ factorRow005Cols016
  refine factorColumnsStep 8 8 ?_ factorRow005Cols008
  refine factorColumnsStep 0 8 ?_ factorRow005Cols000
  exact factorColumnsEmpty 5

private theorem factorRow006Cols000 : FactorBlock 6 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols008 : FactorBlock 6 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols016 : FactorBlock 6 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols024 : FactorBlock 6 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols032 : FactorBlock 6 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols040 : FactorBlock 6 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols048 : FactorBlock 6 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols056 : FactorBlock 6 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols064 : FactorBlock 6 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols072 : FactorBlock 6 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols080 : FactorBlock 6 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols088 : FactorBlock 6 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols096 : FactorBlock 6 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols104 : FactorBlock 6 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols112 : FactorBlock 6 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols120 : FactorBlock 6 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols128 : FactorBlock 6 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006Cols136 : FactorBlock 6 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow006 : FactorRow 6 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow006Cols136
  refine factorColumnsStep 128 8 ?_ factorRow006Cols128
  refine factorColumnsStep 120 8 ?_ factorRow006Cols120
  refine factorColumnsStep 112 8 ?_ factorRow006Cols112
  refine factorColumnsStep 104 8 ?_ factorRow006Cols104
  refine factorColumnsStep 96 8 ?_ factorRow006Cols096
  refine factorColumnsStep 88 8 ?_ factorRow006Cols088
  refine factorColumnsStep 80 8 ?_ factorRow006Cols080
  refine factorColumnsStep 72 8 ?_ factorRow006Cols072
  refine factorColumnsStep 64 8 ?_ factorRow006Cols064
  refine factorColumnsStep 56 8 ?_ factorRow006Cols056
  refine factorColumnsStep 48 8 ?_ factorRow006Cols048
  refine factorColumnsStep 40 8 ?_ factorRow006Cols040
  refine factorColumnsStep 32 8 ?_ factorRow006Cols032
  refine factorColumnsStep 24 8 ?_ factorRow006Cols024
  refine factorColumnsStep 16 8 ?_ factorRow006Cols016
  refine factorColumnsStep 8 8 ?_ factorRow006Cols008
  refine factorColumnsStep 0 8 ?_ factorRow006Cols000
  exact factorColumnsEmpty 6

private theorem factorRow007Cols000 : FactorBlock 7 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols008 : FactorBlock 7 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols016 : FactorBlock 7 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols024 : FactorBlock 7 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols032 : FactorBlock 7 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols040 : FactorBlock 7 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols048 : FactorBlock 7 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols056 : FactorBlock 7 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols064 : FactorBlock 7 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols072 : FactorBlock 7 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols080 : FactorBlock 7 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols088 : FactorBlock 7 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols096 : FactorBlock 7 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols104 : FactorBlock 7 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols112 : FactorBlock 7 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols120 : FactorBlock 7 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols128 : FactorBlock 7 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007Cols136 : FactorBlock 7 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow007 : FactorRow 7 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow007Cols136
  refine factorColumnsStep 128 8 ?_ factorRow007Cols128
  refine factorColumnsStep 120 8 ?_ factorRow007Cols120
  refine factorColumnsStep 112 8 ?_ factorRow007Cols112
  refine factorColumnsStep 104 8 ?_ factorRow007Cols104
  refine factorColumnsStep 96 8 ?_ factorRow007Cols096
  refine factorColumnsStep 88 8 ?_ factorRow007Cols088
  refine factorColumnsStep 80 8 ?_ factorRow007Cols080
  refine factorColumnsStep 72 8 ?_ factorRow007Cols072
  refine factorColumnsStep 64 8 ?_ factorRow007Cols064
  refine factorColumnsStep 56 8 ?_ factorRow007Cols056
  refine factorColumnsStep 48 8 ?_ factorRow007Cols048
  refine factorColumnsStep 40 8 ?_ factorRow007Cols040
  refine factorColumnsStep 32 8 ?_ factorRow007Cols032
  refine factorColumnsStep 24 8 ?_ factorRow007Cols024
  refine factorColumnsStep 16 8 ?_ factorRow007Cols016
  refine factorColumnsStep 8 8 ?_ factorRow007Cols008
  refine factorColumnsStep 0 8 ?_ factorRow007Cols000
  exact factorColumnsEmpty 7

private theorem factorRow008Cols000 : FactorBlock 8 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols008 : FactorBlock 8 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols016 : FactorBlock 8 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols024 : FactorBlock 8 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols032 : FactorBlock 8 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols040 : FactorBlock 8 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols048 : FactorBlock 8 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols056 : FactorBlock 8 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols064 : FactorBlock 8 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols072 : FactorBlock 8 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols080 : FactorBlock 8 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols088 : FactorBlock 8 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols096 : FactorBlock 8 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols104 : FactorBlock 8 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols112 : FactorBlock 8 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols120 : FactorBlock 8 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols128 : FactorBlock 8 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008Cols136 : FactorBlock 8 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow008 : FactorRow 8 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow008Cols136
  refine factorColumnsStep 128 8 ?_ factorRow008Cols128
  refine factorColumnsStep 120 8 ?_ factorRow008Cols120
  refine factorColumnsStep 112 8 ?_ factorRow008Cols112
  refine factorColumnsStep 104 8 ?_ factorRow008Cols104
  refine factorColumnsStep 96 8 ?_ factorRow008Cols096
  refine factorColumnsStep 88 8 ?_ factorRow008Cols088
  refine factorColumnsStep 80 8 ?_ factorRow008Cols080
  refine factorColumnsStep 72 8 ?_ factorRow008Cols072
  refine factorColumnsStep 64 8 ?_ factorRow008Cols064
  refine factorColumnsStep 56 8 ?_ factorRow008Cols056
  refine factorColumnsStep 48 8 ?_ factorRow008Cols048
  refine factorColumnsStep 40 8 ?_ factorRow008Cols040
  refine factorColumnsStep 32 8 ?_ factorRow008Cols032
  refine factorColumnsStep 24 8 ?_ factorRow008Cols024
  refine factorColumnsStep 16 8 ?_ factorRow008Cols016
  refine factorColumnsStep 8 8 ?_ factorRow008Cols008
  refine factorColumnsStep 0 8 ?_ factorRow008Cols000
  exact factorColumnsEmpty 8

private theorem factorRow009Cols000 : FactorBlock 9 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols008 : FactorBlock 9 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols016 : FactorBlock 9 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols024 : FactorBlock 9 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols032 : FactorBlock 9 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols040 : FactorBlock 9 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols048 : FactorBlock 9 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols056 : FactorBlock 9 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols064 : FactorBlock 9 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols072 : FactorBlock 9 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols080 : FactorBlock 9 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols088 : FactorBlock 9 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols096 : FactorBlock 9 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols104 : FactorBlock 9 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols112 : FactorBlock 9 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols120 : FactorBlock 9 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols128 : FactorBlock 9 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009Cols136 : FactorBlock 9 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow009 : FactorRow 9 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow009Cols136
  refine factorColumnsStep 128 8 ?_ factorRow009Cols128
  refine factorColumnsStep 120 8 ?_ factorRow009Cols120
  refine factorColumnsStep 112 8 ?_ factorRow009Cols112
  refine factorColumnsStep 104 8 ?_ factorRow009Cols104
  refine factorColumnsStep 96 8 ?_ factorRow009Cols096
  refine factorColumnsStep 88 8 ?_ factorRow009Cols088
  refine factorColumnsStep 80 8 ?_ factorRow009Cols080
  refine factorColumnsStep 72 8 ?_ factorRow009Cols072
  refine factorColumnsStep 64 8 ?_ factorRow009Cols064
  refine factorColumnsStep 56 8 ?_ factorRow009Cols056
  refine factorColumnsStep 48 8 ?_ factorRow009Cols048
  refine factorColumnsStep 40 8 ?_ factorRow009Cols040
  refine factorColumnsStep 32 8 ?_ factorRow009Cols032
  refine factorColumnsStep 24 8 ?_ factorRow009Cols024
  refine factorColumnsStep 16 8 ?_ factorRow009Cols016
  refine factorColumnsStep 8 8 ?_ factorRow009Cols008
  refine factorColumnsStep 0 8 ?_ factorRow009Cols000
  exact factorColumnsEmpty 9

private theorem factorRow010Cols000 : FactorBlock 10 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols008 : FactorBlock 10 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols016 : FactorBlock 10 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols024 : FactorBlock 10 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols032 : FactorBlock 10 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols040 : FactorBlock 10 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols048 : FactorBlock 10 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols056 : FactorBlock 10 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols064 : FactorBlock 10 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols072 : FactorBlock 10 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols080 : FactorBlock 10 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols088 : FactorBlock 10 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols096 : FactorBlock 10 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols104 : FactorBlock 10 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols112 : FactorBlock 10 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols120 : FactorBlock 10 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols128 : FactorBlock 10 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010Cols136 : FactorBlock 10 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow010 : FactorRow 10 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow010Cols136
  refine factorColumnsStep 128 8 ?_ factorRow010Cols128
  refine factorColumnsStep 120 8 ?_ factorRow010Cols120
  refine factorColumnsStep 112 8 ?_ factorRow010Cols112
  refine factorColumnsStep 104 8 ?_ factorRow010Cols104
  refine factorColumnsStep 96 8 ?_ factorRow010Cols096
  refine factorColumnsStep 88 8 ?_ factorRow010Cols088
  refine factorColumnsStep 80 8 ?_ factorRow010Cols080
  refine factorColumnsStep 72 8 ?_ factorRow010Cols072
  refine factorColumnsStep 64 8 ?_ factorRow010Cols064
  refine factorColumnsStep 56 8 ?_ factorRow010Cols056
  refine factorColumnsStep 48 8 ?_ factorRow010Cols048
  refine factorColumnsStep 40 8 ?_ factorRow010Cols040
  refine factorColumnsStep 32 8 ?_ factorRow010Cols032
  refine factorColumnsStep 24 8 ?_ factorRow010Cols024
  refine factorColumnsStep 16 8 ?_ factorRow010Cols016
  refine factorColumnsStep 8 8 ?_ factorRow010Cols008
  refine factorColumnsStep 0 8 ?_ factorRow010Cols000
  exact factorColumnsEmpty 10

private theorem factorRow011Cols000 : FactorBlock 11 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols008 : FactorBlock 11 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols016 : FactorBlock 11 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols024 : FactorBlock 11 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols032 : FactorBlock 11 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols040 : FactorBlock 11 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols048 : FactorBlock 11 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols056 : FactorBlock 11 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols064 : FactorBlock 11 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols072 : FactorBlock 11 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols080 : FactorBlock 11 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols088 : FactorBlock 11 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols096 : FactorBlock 11 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols104 : FactorBlock 11 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols112 : FactorBlock 11 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols120 : FactorBlock 11 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols128 : FactorBlock 11 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011Cols136 : FactorBlock 11 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow011 : FactorRow 11 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow011Cols136
  refine factorColumnsStep 128 8 ?_ factorRow011Cols128
  refine factorColumnsStep 120 8 ?_ factorRow011Cols120
  refine factorColumnsStep 112 8 ?_ factorRow011Cols112
  refine factorColumnsStep 104 8 ?_ factorRow011Cols104
  refine factorColumnsStep 96 8 ?_ factorRow011Cols096
  refine factorColumnsStep 88 8 ?_ factorRow011Cols088
  refine factorColumnsStep 80 8 ?_ factorRow011Cols080
  refine factorColumnsStep 72 8 ?_ factorRow011Cols072
  refine factorColumnsStep 64 8 ?_ factorRow011Cols064
  refine factorColumnsStep 56 8 ?_ factorRow011Cols056
  refine factorColumnsStep 48 8 ?_ factorRow011Cols048
  refine factorColumnsStep 40 8 ?_ factorRow011Cols040
  refine factorColumnsStep 32 8 ?_ factorRow011Cols032
  refine factorColumnsStep 24 8 ?_ factorRow011Cols024
  refine factorColumnsStep 16 8 ?_ factorRow011Cols016
  refine factorColumnsStep 8 8 ?_ factorRow011Cols008
  refine factorColumnsStep 0 8 ?_ factorRow011Cols000
  exact factorColumnsEmpty 11

private theorem factorRow012Cols000 : FactorBlock 12 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols008 : FactorBlock 12 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols016 : FactorBlock 12 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols024 : FactorBlock 12 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols032 : FactorBlock 12 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols040 : FactorBlock 12 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols048 : FactorBlock 12 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols056 : FactorBlock 12 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols064 : FactorBlock 12 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols072 : FactorBlock 12 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols080 : FactorBlock 12 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols088 : FactorBlock 12 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols096 : FactorBlock 12 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols104 : FactorBlock 12 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols112 : FactorBlock 12 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols120 : FactorBlock 12 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols128 : FactorBlock 12 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012Cols136 : FactorBlock 12 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow012 : FactorRow 12 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow012Cols136
  refine factorColumnsStep 128 8 ?_ factorRow012Cols128
  refine factorColumnsStep 120 8 ?_ factorRow012Cols120
  refine factorColumnsStep 112 8 ?_ factorRow012Cols112
  refine factorColumnsStep 104 8 ?_ factorRow012Cols104
  refine factorColumnsStep 96 8 ?_ factorRow012Cols096
  refine factorColumnsStep 88 8 ?_ factorRow012Cols088
  refine factorColumnsStep 80 8 ?_ factorRow012Cols080
  refine factorColumnsStep 72 8 ?_ factorRow012Cols072
  refine factorColumnsStep 64 8 ?_ factorRow012Cols064
  refine factorColumnsStep 56 8 ?_ factorRow012Cols056
  refine factorColumnsStep 48 8 ?_ factorRow012Cols048
  refine factorColumnsStep 40 8 ?_ factorRow012Cols040
  refine factorColumnsStep 32 8 ?_ factorRow012Cols032
  refine factorColumnsStep 24 8 ?_ factorRow012Cols024
  refine factorColumnsStep 16 8 ?_ factorRow012Cols016
  refine factorColumnsStep 8 8 ?_ factorRow012Cols008
  refine factorColumnsStep 0 8 ?_ factorRow012Cols000
  exact factorColumnsEmpty 12

private theorem factorRow013Cols000 : FactorBlock 13 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols008 : FactorBlock 13 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols016 : FactorBlock 13 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols024 : FactorBlock 13 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols032 : FactorBlock 13 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols040 : FactorBlock 13 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols048 : FactorBlock 13 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols056 : FactorBlock 13 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols064 : FactorBlock 13 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols072 : FactorBlock 13 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols080 : FactorBlock 13 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols088 : FactorBlock 13 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols096 : FactorBlock 13 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols104 : FactorBlock 13 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols112 : FactorBlock 13 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols120 : FactorBlock 13 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols128 : FactorBlock 13 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013Cols136 : FactorBlock 13 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow013 : FactorRow 13 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow013Cols136
  refine factorColumnsStep 128 8 ?_ factorRow013Cols128
  refine factorColumnsStep 120 8 ?_ factorRow013Cols120
  refine factorColumnsStep 112 8 ?_ factorRow013Cols112
  refine factorColumnsStep 104 8 ?_ factorRow013Cols104
  refine factorColumnsStep 96 8 ?_ factorRow013Cols096
  refine factorColumnsStep 88 8 ?_ factorRow013Cols088
  refine factorColumnsStep 80 8 ?_ factorRow013Cols080
  refine factorColumnsStep 72 8 ?_ factorRow013Cols072
  refine factorColumnsStep 64 8 ?_ factorRow013Cols064
  refine factorColumnsStep 56 8 ?_ factorRow013Cols056
  refine factorColumnsStep 48 8 ?_ factorRow013Cols048
  refine factorColumnsStep 40 8 ?_ factorRow013Cols040
  refine factorColumnsStep 32 8 ?_ factorRow013Cols032
  refine factorColumnsStep 24 8 ?_ factorRow013Cols024
  refine factorColumnsStep 16 8 ?_ factorRow013Cols016
  refine factorColumnsStep 8 8 ?_ factorRow013Cols008
  refine factorColumnsStep 0 8 ?_ factorRow013Cols000
  exact factorColumnsEmpty 13

private theorem factorRow014Cols000 : FactorBlock 14 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols008 : FactorBlock 14 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols016 : FactorBlock 14 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols024 : FactorBlock 14 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols032 : FactorBlock 14 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols040 : FactorBlock 14 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols048 : FactorBlock 14 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols056 : FactorBlock 14 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols064 : FactorBlock 14 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols072 : FactorBlock 14 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols080 : FactorBlock 14 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols088 : FactorBlock 14 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols096 : FactorBlock 14 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols104 : FactorBlock 14 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols112 : FactorBlock 14 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols120 : FactorBlock 14 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols128 : FactorBlock 14 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014Cols136 : FactorBlock 14 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow014 : FactorRow 14 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow014Cols136
  refine factorColumnsStep 128 8 ?_ factorRow014Cols128
  refine factorColumnsStep 120 8 ?_ factorRow014Cols120
  refine factorColumnsStep 112 8 ?_ factorRow014Cols112
  refine factorColumnsStep 104 8 ?_ factorRow014Cols104
  refine factorColumnsStep 96 8 ?_ factorRow014Cols096
  refine factorColumnsStep 88 8 ?_ factorRow014Cols088
  refine factorColumnsStep 80 8 ?_ factorRow014Cols080
  refine factorColumnsStep 72 8 ?_ factorRow014Cols072
  refine factorColumnsStep 64 8 ?_ factorRow014Cols064
  refine factorColumnsStep 56 8 ?_ factorRow014Cols056
  refine factorColumnsStep 48 8 ?_ factorRow014Cols048
  refine factorColumnsStep 40 8 ?_ factorRow014Cols040
  refine factorColumnsStep 32 8 ?_ factorRow014Cols032
  refine factorColumnsStep 24 8 ?_ factorRow014Cols024
  refine factorColumnsStep 16 8 ?_ factorRow014Cols016
  refine factorColumnsStep 8 8 ?_ factorRow014Cols008
  refine factorColumnsStep 0 8 ?_ factorRow014Cols000
  exact factorColumnsEmpty 14

private theorem factorRow015Cols000 : FactorBlock 15 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols008 : FactorBlock 15 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols016 : FactorBlock 15 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols024 : FactorBlock 15 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols032 : FactorBlock 15 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols040 : FactorBlock 15 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols048 : FactorBlock 15 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols056 : FactorBlock 15 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols064 : FactorBlock 15 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols072 : FactorBlock 15 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols080 : FactorBlock 15 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols088 : FactorBlock 15 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols096 : FactorBlock 15 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols104 : FactorBlock 15 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols112 : FactorBlock 15 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols120 : FactorBlock 15 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols128 : FactorBlock 15 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015Cols136 : FactorBlock 15 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow015 : FactorRow 15 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow015Cols136
  refine factorColumnsStep 128 8 ?_ factorRow015Cols128
  refine factorColumnsStep 120 8 ?_ factorRow015Cols120
  refine factorColumnsStep 112 8 ?_ factorRow015Cols112
  refine factorColumnsStep 104 8 ?_ factorRow015Cols104
  refine factorColumnsStep 96 8 ?_ factorRow015Cols096
  refine factorColumnsStep 88 8 ?_ factorRow015Cols088
  refine factorColumnsStep 80 8 ?_ factorRow015Cols080
  refine factorColumnsStep 72 8 ?_ factorRow015Cols072
  refine factorColumnsStep 64 8 ?_ factorRow015Cols064
  refine factorColumnsStep 56 8 ?_ factorRow015Cols056
  refine factorColumnsStep 48 8 ?_ factorRow015Cols048
  refine factorColumnsStep 40 8 ?_ factorRow015Cols040
  refine factorColumnsStep 32 8 ?_ factorRow015Cols032
  refine factorColumnsStep 24 8 ?_ factorRow015Cols024
  refine factorColumnsStep 16 8 ?_ factorRow015Cols016
  refine factorColumnsStep 8 8 ?_ factorRow015Cols008
  refine factorColumnsStep 0 8 ?_ factorRow015Cols000
  exact factorColumnsEmpty 15

private theorem factorRow016Cols000 : FactorBlock 16 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols008 : FactorBlock 16 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols016 : FactorBlock 16 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols024 : FactorBlock 16 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols032 : FactorBlock 16 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols040 : FactorBlock 16 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols048 : FactorBlock 16 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols056 : FactorBlock 16 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols064 : FactorBlock 16 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols072 : FactorBlock 16 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols080 : FactorBlock 16 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols088 : FactorBlock 16 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols096 : FactorBlock 16 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols104 : FactorBlock 16 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols112 : FactorBlock 16 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols120 : FactorBlock 16 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols128 : FactorBlock 16 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016Cols136 : FactorBlock 16 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow016 : FactorRow 16 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow016Cols136
  refine factorColumnsStep 128 8 ?_ factorRow016Cols128
  refine factorColumnsStep 120 8 ?_ factorRow016Cols120
  refine factorColumnsStep 112 8 ?_ factorRow016Cols112
  refine factorColumnsStep 104 8 ?_ factorRow016Cols104
  refine factorColumnsStep 96 8 ?_ factorRow016Cols096
  refine factorColumnsStep 88 8 ?_ factorRow016Cols088
  refine factorColumnsStep 80 8 ?_ factorRow016Cols080
  refine factorColumnsStep 72 8 ?_ factorRow016Cols072
  refine factorColumnsStep 64 8 ?_ factorRow016Cols064
  refine factorColumnsStep 56 8 ?_ factorRow016Cols056
  refine factorColumnsStep 48 8 ?_ factorRow016Cols048
  refine factorColumnsStep 40 8 ?_ factorRow016Cols040
  refine factorColumnsStep 32 8 ?_ factorRow016Cols032
  refine factorColumnsStep 24 8 ?_ factorRow016Cols024
  refine factorColumnsStep 16 8 ?_ factorRow016Cols016
  refine factorColumnsStep 8 8 ?_ factorRow016Cols008
  refine factorColumnsStep 0 8 ?_ factorRow016Cols000
  exact factorColumnsEmpty 16

private theorem factorRow017Cols000 : FactorBlock 17 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols008 : FactorBlock 17 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols016 : FactorBlock 17 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols024 : FactorBlock 17 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols032 : FactorBlock 17 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols040 : FactorBlock 17 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols048 : FactorBlock 17 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols056 : FactorBlock 17 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols064 : FactorBlock 17 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols072 : FactorBlock 17 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols080 : FactorBlock 17 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols088 : FactorBlock 17 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols096 : FactorBlock 17 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols104 : FactorBlock 17 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols112 : FactorBlock 17 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols120 : FactorBlock 17 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols128 : FactorBlock 17 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017Cols136 : FactorBlock 17 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow017 : FactorRow 17 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow017Cols136
  refine factorColumnsStep 128 8 ?_ factorRow017Cols128
  refine factorColumnsStep 120 8 ?_ factorRow017Cols120
  refine factorColumnsStep 112 8 ?_ factorRow017Cols112
  refine factorColumnsStep 104 8 ?_ factorRow017Cols104
  refine factorColumnsStep 96 8 ?_ factorRow017Cols096
  refine factorColumnsStep 88 8 ?_ factorRow017Cols088
  refine factorColumnsStep 80 8 ?_ factorRow017Cols080
  refine factorColumnsStep 72 8 ?_ factorRow017Cols072
  refine factorColumnsStep 64 8 ?_ factorRow017Cols064
  refine factorColumnsStep 56 8 ?_ factorRow017Cols056
  refine factorColumnsStep 48 8 ?_ factorRow017Cols048
  refine factorColumnsStep 40 8 ?_ factorRow017Cols040
  refine factorColumnsStep 32 8 ?_ factorRow017Cols032
  refine factorColumnsStep 24 8 ?_ factorRow017Cols024
  refine factorColumnsStep 16 8 ?_ factorRow017Cols016
  refine factorColumnsStep 8 8 ?_ factorRow017Cols008
  refine factorColumnsStep 0 8 ?_ factorRow017Cols000
  exact factorColumnsEmpty 17

private theorem factorRow018Cols000 : FactorBlock 18 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols008 : FactorBlock 18 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols016 : FactorBlock 18 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols024 : FactorBlock 18 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols032 : FactorBlock 18 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols040 : FactorBlock 18 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols048 : FactorBlock 18 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols056 : FactorBlock 18 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols064 : FactorBlock 18 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols072 : FactorBlock 18 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols080 : FactorBlock 18 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols088 : FactorBlock 18 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols096 : FactorBlock 18 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols104 : FactorBlock 18 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols112 : FactorBlock 18 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols120 : FactorBlock 18 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols128 : FactorBlock 18 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018Cols136 : FactorBlock 18 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow018 : FactorRow 18 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow018Cols136
  refine factorColumnsStep 128 8 ?_ factorRow018Cols128
  refine factorColumnsStep 120 8 ?_ factorRow018Cols120
  refine factorColumnsStep 112 8 ?_ factorRow018Cols112
  refine factorColumnsStep 104 8 ?_ factorRow018Cols104
  refine factorColumnsStep 96 8 ?_ factorRow018Cols096
  refine factorColumnsStep 88 8 ?_ factorRow018Cols088
  refine factorColumnsStep 80 8 ?_ factorRow018Cols080
  refine factorColumnsStep 72 8 ?_ factorRow018Cols072
  refine factorColumnsStep 64 8 ?_ factorRow018Cols064
  refine factorColumnsStep 56 8 ?_ factorRow018Cols056
  refine factorColumnsStep 48 8 ?_ factorRow018Cols048
  refine factorColumnsStep 40 8 ?_ factorRow018Cols040
  refine factorColumnsStep 32 8 ?_ factorRow018Cols032
  refine factorColumnsStep 24 8 ?_ factorRow018Cols024
  refine factorColumnsStep 16 8 ?_ factorRow018Cols016
  refine factorColumnsStep 8 8 ?_ factorRow018Cols008
  refine factorColumnsStep 0 8 ?_ factorRow018Cols000
  exact factorColumnsEmpty 18

private theorem factorRow019Cols000 : FactorBlock 19 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols008 : FactorBlock 19 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols016 : FactorBlock 19 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols024 : FactorBlock 19 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols032 : FactorBlock 19 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols040 : FactorBlock 19 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols048 : FactorBlock 19 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols056 : FactorBlock 19 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols064 : FactorBlock 19 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols072 : FactorBlock 19 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols080 : FactorBlock 19 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols088 : FactorBlock 19 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols096 : FactorBlock 19 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols104 : FactorBlock 19 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols112 : FactorBlock 19 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols120 : FactorBlock 19 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols128 : FactorBlock 19 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019Cols136 : FactorBlock 19 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow019 : FactorRow 19 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow019Cols136
  refine factorColumnsStep 128 8 ?_ factorRow019Cols128
  refine factorColumnsStep 120 8 ?_ factorRow019Cols120
  refine factorColumnsStep 112 8 ?_ factorRow019Cols112
  refine factorColumnsStep 104 8 ?_ factorRow019Cols104
  refine factorColumnsStep 96 8 ?_ factorRow019Cols096
  refine factorColumnsStep 88 8 ?_ factorRow019Cols088
  refine factorColumnsStep 80 8 ?_ factorRow019Cols080
  refine factorColumnsStep 72 8 ?_ factorRow019Cols072
  refine factorColumnsStep 64 8 ?_ factorRow019Cols064
  refine factorColumnsStep 56 8 ?_ factorRow019Cols056
  refine factorColumnsStep 48 8 ?_ factorRow019Cols048
  refine factorColumnsStep 40 8 ?_ factorRow019Cols040
  refine factorColumnsStep 32 8 ?_ factorRow019Cols032
  refine factorColumnsStep 24 8 ?_ factorRow019Cols024
  refine factorColumnsStep 16 8 ?_ factorRow019Cols016
  refine factorColumnsStep 8 8 ?_ factorRow019Cols008
  refine factorColumnsStep 0 8 ?_ factorRow019Cols000
  exact factorColumnsEmpty 19

private theorem factorRow020Cols000 : FactorBlock 20 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols008 : FactorBlock 20 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols016 : FactorBlock 20 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols024 : FactorBlock 20 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols032 : FactorBlock 20 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols040 : FactorBlock 20 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols048 : FactorBlock 20 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols056 : FactorBlock 20 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols064 : FactorBlock 20 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols072 : FactorBlock 20 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols080 : FactorBlock 20 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols088 : FactorBlock 20 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols096 : FactorBlock 20 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols104 : FactorBlock 20 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols112 : FactorBlock 20 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols120 : FactorBlock 20 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols128 : FactorBlock 20 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020Cols136 : FactorBlock 20 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow020 : FactorRow 20 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow020Cols136
  refine factorColumnsStep 128 8 ?_ factorRow020Cols128
  refine factorColumnsStep 120 8 ?_ factorRow020Cols120
  refine factorColumnsStep 112 8 ?_ factorRow020Cols112
  refine factorColumnsStep 104 8 ?_ factorRow020Cols104
  refine factorColumnsStep 96 8 ?_ factorRow020Cols096
  refine factorColumnsStep 88 8 ?_ factorRow020Cols088
  refine factorColumnsStep 80 8 ?_ factorRow020Cols080
  refine factorColumnsStep 72 8 ?_ factorRow020Cols072
  refine factorColumnsStep 64 8 ?_ factorRow020Cols064
  refine factorColumnsStep 56 8 ?_ factorRow020Cols056
  refine factorColumnsStep 48 8 ?_ factorRow020Cols048
  refine factorColumnsStep 40 8 ?_ factorRow020Cols040
  refine factorColumnsStep 32 8 ?_ factorRow020Cols032
  refine factorColumnsStep 24 8 ?_ factorRow020Cols024
  refine factorColumnsStep 16 8 ?_ factorRow020Cols016
  refine factorColumnsStep 8 8 ?_ factorRow020Cols008
  refine factorColumnsStep 0 8 ?_ factorRow020Cols000
  exact factorColumnsEmpty 20

private theorem factorRow021Cols000 : FactorBlock 21 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols008 : FactorBlock 21 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols016 : FactorBlock 21 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols024 : FactorBlock 21 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols032 : FactorBlock 21 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols040 : FactorBlock 21 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols048 : FactorBlock 21 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols056 : FactorBlock 21 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols064 : FactorBlock 21 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols072 : FactorBlock 21 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols080 : FactorBlock 21 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols088 : FactorBlock 21 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols096 : FactorBlock 21 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols104 : FactorBlock 21 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols112 : FactorBlock 21 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols120 : FactorBlock 21 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols128 : FactorBlock 21 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021Cols136 : FactorBlock 21 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow021 : FactorRow 21 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow021Cols136
  refine factorColumnsStep 128 8 ?_ factorRow021Cols128
  refine factorColumnsStep 120 8 ?_ factorRow021Cols120
  refine factorColumnsStep 112 8 ?_ factorRow021Cols112
  refine factorColumnsStep 104 8 ?_ factorRow021Cols104
  refine factorColumnsStep 96 8 ?_ factorRow021Cols096
  refine factorColumnsStep 88 8 ?_ factorRow021Cols088
  refine factorColumnsStep 80 8 ?_ factorRow021Cols080
  refine factorColumnsStep 72 8 ?_ factorRow021Cols072
  refine factorColumnsStep 64 8 ?_ factorRow021Cols064
  refine factorColumnsStep 56 8 ?_ factorRow021Cols056
  refine factorColumnsStep 48 8 ?_ factorRow021Cols048
  refine factorColumnsStep 40 8 ?_ factorRow021Cols040
  refine factorColumnsStep 32 8 ?_ factorRow021Cols032
  refine factorColumnsStep 24 8 ?_ factorRow021Cols024
  refine factorColumnsStep 16 8 ?_ factorRow021Cols016
  refine factorColumnsStep 8 8 ?_ factorRow021Cols008
  refine factorColumnsStep 0 8 ?_ factorRow021Cols000
  exact factorColumnsEmpty 21

private theorem factorRow022Cols000 : FactorBlock 22 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols008 : FactorBlock 22 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols016 : FactorBlock 22 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols024 : FactorBlock 22 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols032 : FactorBlock 22 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols040 : FactorBlock 22 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols048 : FactorBlock 22 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols056 : FactorBlock 22 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols064 : FactorBlock 22 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols072 : FactorBlock 22 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols080 : FactorBlock 22 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols088 : FactorBlock 22 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols096 : FactorBlock 22 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols104 : FactorBlock 22 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols112 : FactorBlock 22 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols120 : FactorBlock 22 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols128 : FactorBlock 22 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022Cols136 : FactorBlock 22 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow022 : FactorRow 22 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow022Cols136
  refine factorColumnsStep 128 8 ?_ factorRow022Cols128
  refine factorColumnsStep 120 8 ?_ factorRow022Cols120
  refine factorColumnsStep 112 8 ?_ factorRow022Cols112
  refine factorColumnsStep 104 8 ?_ factorRow022Cols104
  refine factorColumnsStep 96 8 ?_ factorRow022Cols096
  refine factorColumnsStep 88 8 ?_ factorRow022Cols088
  refine factorColumnsStep 80 8 ?_ factorRow022Cols080
  refine factorColumnsStep 72 8 ?_ factorRow022Cols072
  refine factorColumnsStep 64 8 ?_ factorRow022Cols064
  refine factorColumnsStep 56 8 ?_ factorRow022Cols056
  refine factorColumnsStep 48 8 ?_ factorRow022Cols048
  refine factorColumnsStep 40 8 ?_ factorRow022Cols040
  refine factorColumnsStep 32 8 ?_ factorRow022Cols032
  refine factorColumnsStep 24 8 ?_ factorRow022Cols024
  refine factorColumnsStep 16 8 ?_ factorRow022Cols016
  refine factorColumnsStep 8 8 ?_ factorRow022Cols008
  refine factorColumnsStep 0 8 ?_ factorRow022Cols000
  exact factorColumnsEmpty 22

private theorem factorRow023Cols000 : FactorBlock 23 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols008 : FactorBlock 23 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols016 : FactorBlock 23 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols024 : FactorBlock 23 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols032 : FactorBlock 23 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols040 : FactorBlock 23 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols048 : FactorBlock 23 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols056 : FactorBlock 23 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols064 : FactorBlock 23 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols072 : FactorBlock 23 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols080 : FactorBlock 23 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols088 : FactorBlock 23 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols096 : FactorBlock 23 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols104 : FactorBlock 23 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols112 : FactorBlock 23 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols120 : FactorBlock 23 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols128 : FactorBlock 23 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023Cols136 : FactorBlock 23 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow023 : FactorRow 23 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow023Cols136
  refine factorColumnsStep 128 8 ?_ factorRow023Cols128
  refine factorColumnsStep 120 8 ?_ factorRow023Cols120
  refine factorColumnsStep 112 8 ?_ factorRow023Cols112
  refine factorColumnsStep 104 8 ?_ factorRow023Cols104
  refine factorColumnsStep 96 8 ?_ factorRow023Cols096
  refine factorColumnsStep 88 8 ?_ factorRow023Cols088
  refine factorColumnsStep 80 8 ?_ factorRow023Cols080
  refine factorColumnsStep 72 8 ?_ factorRow023Cols072
  refine factorColumnsStep 64 8 ?_ factorRow023Cols064
  refine factorColumnsStep 56 8 ?_ factorRow023Cols056
  refine factorColumnsStep 48 8 ?_ factorRow023Cols048
  refine factorColumnsStep 40 8 ?_ factorRow023Cols040
  refine factorColumnsStep 32 8 ?_ factorRow023Cols032
  refine factorColumnsStep 24 8 ?_ factorRow023Cols024
  refine factorColumnsStep 16 8 ?_ factorRow023Cols016
  refine factorColumnsStep 8 8 ?_ factorRow023Cols008
  refine factorColumnsStep 0 8 ?_ factorRow023Cols000
  exact factorColumnsEmpty 23

private theorem factorRow024Cols000 : FactorBlock 24 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols008 : FactorBlock 24 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols016 : FactorBlock 24 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols024 : FactorBlock 24 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols032 : FactorBlock 24 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols040 : FactorBlock 24 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols048 : FactorBlock 24 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols056 : FactorBlock 24 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols064 : FactorBlock 24 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols072 : FactorBlock 24 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols080 : FactorBlock 24 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols088 : FactorBlock 24 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols096 : FactorBlock 24 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols104 : FactorBlock 24 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols112 : FactorBlock 24 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols120 : FactorBlock 24 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols128 : FactorBlock 24 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024Cols136 : FactorBlock 24 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow024 : FactorRow 24 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow024Cols136
  refine factorColumnsStep 128 8 ?_ factorRow024Cols128
  refine factorColumnsStep 120 8 ?_ factorRow024Cols120
  refine factorColumnsStep 112 8 ?_ factorRow024Cols112
  refine factorColumnsStep 104 8 ?_ factorRow024Cols104
  refine factorColumnsStep 96 8 ?_ factorRow024Cols096
  refine factorColumnsStep 88 8 ?_ factorRow024Cols088
  refine factorColumnsStep 80 8 ?_ factorRow024Cols080
  refine factorColumnsStep 72 8 ?_ factorRow024Cols072
  refine factorColumnsStep 64 8 ?_ factorRow024Cols064
  refine factorColumnsStep 56 8 ?_ factorRow024Cols056
  refine factorColumnsStep 48 8 ?_ factorRow024Cols048
  refine factorColumnsStep 40 8 ?_ factorRow024Cols040
  refine factorColumnsStep 32 8 ?_ factorRow024Cols032
  refine factorColumnsStep 24 8 ?_ factorRow024Cols024
  refine factorColumnsStep 16 8 ?_ factorRow024Cols016
  refine factorColumnsStep 8 8 ?_ factorRow024Cols008
  refine factorColumnsStep 0 8 ?_ factorRow024Cols000
  exact factorColumnsEmpty 24

private theorem factorRow025Cols000 : FactorBlock 25 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols008 : FactorBlock 25 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols016 : FactorBlock 25 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols024 : FactorBlock 25 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols032 : FactorBlock 25 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols040 : FactorBlock 25 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols048 : FactorBlock 25 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols056 : FactorBlock 25 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols064 : FactorBlock 25 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols072 : FactorBlock 25 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols080 : FactorBlock 25 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols088 : FactorBlock 25 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols096 : FactorBlock 25 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols104 : FactorBlock 25 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols112 : FactorBlock 25 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols120 : FactorBlock 25 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols128 : FactorBlock 25 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025Cols136 : FactorBlock 25 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow025 : FactorRow 25 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow025Cols136
  refine factorColumnsStep 128 8 ?_ factorRow025Cols128
  refine factorColumnsStep 120 8 ?_ factorRow025Cols120
  refine factorColumnsStep 112 8 ?_ factorRow025Cols112
  refine factorColumnsStep 104 8 ?_ factorRow025Cols104
  refine factorColumnsStep 96 8 ?_ factorRow025Cols096
  refine factorColumnsStep 88 8 ?_ factorRow025Cols088
  refine factorColumnsStep 80 8 ?_ factorRow025Cols080
  refine factorColumnsStep 72 8 ?_ factorRow025Cols072
  refine factorColumnsStep 64 8 ?_ factorRow025Cols064
  refine factorColumnsStep 56 8 ?_ factorRow025Cols056
  refine factorColumnsStep 48 8 ?_ factorRow025Cols048
  refine factorColumnsStep 40 8 ?_ factorRow025Cols040
  refine factorColumnsStep 32 8 ?_ factorRow025Cols032
  refine factorColumnsStep 24 8 ?_ factorRow025Cols024
  refine factorColumnsStep 16 8 ?_ factorRow025Cols016
  refine factorColumnsStep 8 8 ?_ factorRow025Cols008
  refine factorColumnsStep 0 8 ?_ factorRow025Cols000
  exact factorColumnsEmpty 25

private theorem factorRow026Cols000 : FactorBlock 26 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols008 : FactorBlock 26 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols016 : FactorBlock 26 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols024 : FactorBlock 26 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols032 : FactorBlock 26 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols040 : FactorBlock 26 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols048 : FactorBlock 26 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols056 : FactorBlock 26 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols064 : FactorBlock 26 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols072 : FactorBlock 26 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols080 : FactorBlock 26 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols088 : FactorBlock 26 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols096 : FactorBlock 26 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols104 : FactorBlock 26 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols112 : FactorBlock 26 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols120 : FactorBlock 26 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols128 : FactorBlock 26 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026Cols136 : FactorBlock 26 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow026 : FactorRow 26 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow026Cols136
  refine factorColumnsStep 128 8 ?_ factorRow026Cols128
  refine factorColumnsStep 120 8 ?_ factorRow026Cols120
  refine factorColumnsStep 112 8 ?_ factorRow026Cols112
  refine factorColumnsStep 104 8 ?_ factorRow026Cols104
  refine factorColumnsStep 96 8 ?_ factorRow026Cols096
  refine factorColumnsStep 88 8 ?_ factorRow026Cols088
  refine factorColumnsStep 80 8 ?_ factorRow026Cols080
  refine factorColumnsStep 72 8 ?_ factorRow026Cols072
  refine factorColumnsStep 64 8 ?_ factorRow026Cols064
  refine factorColumnsStep 56 8 ?_ factorRow026Cols056
  refine factorColumnsStep 48 8 ?_ factorRow026Cols048
  refine factorColumnsStep 40 8 ?_ factorRow026Cols040
  refine factorColumnsStep 32 8 ?_ factorRow026Cols032
  refine factorColumnsStep 24 8 ?_ factorRow026Cols024
  refine factorColumnsStep 16 8 ?_ factorRow026Cols016
  refine factorColumnsStep 8 8 ?_ factorRow026Cols008
  refine factorColumnsStep 0 8 ?_ factorRow026Cols000
  exact factorColumnsEmpty 26

private theorem factorRow027Cols000 : FactorBlock 27 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols008 : FactorBlock 27 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols016 : FactorBlock 27 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols024 : FactorBlock 27 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols032 : FactorBlock 27 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols040 : FactorBlock 27 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols048 : FactorBlock 27 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols056 : FactorBlock 27 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols064 : FactorBlock 27 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols072 : FactorBlock 27 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols080 : FactorBlock 27 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols088 : FactorBlock 27 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols096 : FactorBlock 27 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols104 : FactorBlock 27 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols112 : FactorBlock 27 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols120 : FactorBlock 27 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols128 : FactorBlock 27 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027Cols136 : FactorBlock 27 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow027 : FactorRow 27 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow027Cols136
  refine factorColumnsStep 128 8 ?_ factorRow027Cols128
  refine factorColumnsStep 120 8 ?_ factorRow027Cols120
  refine factorColumnsStep 112 8 ?_ factorRow027Cols112
  refine factorColumnsStep 104 8 ?_ factorRow027Cols104
  refine factorColumnsStep 96 8 ?_ factorRow027Cols096
  refine factorColumnsStep 88 8 ?_ factorRow027Cols088
  refine factorColumnsStep 80 8 ?_ factorRow027Cols080
  refine factorColumnsStep 72 8 ?_ factorRow027Cols072
  refine factorColumnsStep 64 8 ?_ factorRow027Cols064
  refine factorColumnsStep 56 8 ?_ factorRow027Cols056
  refine factorColumnsStep 48 8 ?_ factorRow027Cols048
  refine factorColumnsStep 40 8 ?_ factorRow027Cols040
  refine factorColumnsStep 32 8 ?_ factorRow027Cols032
  refine factorColumnsStep 24 8 ?_ factorRow027Cols024
  refine factorColumnsStep 16 8 ?_ factorRow027Cols016
  refine factorColumnsStep 8 8 ?_ factorRow027Cols008
  refine factorColumnsStep 0 8 ?_ factorRow027Cols000
  exact factorColumnsEmpty 27

private theorem factorRow028Cols000 : FactorBlock 28 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols008 : FactorBlock 28 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols016 : FactorBlock 28 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols024 : FactorBlock 28 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols032 : FactorBlock 28 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols040 : FactorBlock 28 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols048 : FactorBlock 28 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols056 : FactorBlock 28 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols064 : FactorBlock 28 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols072 : FactorBlock 28 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols080 : FactorBlock 28 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols088 : FactorBlock 28 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols096 : FactorBlock 28 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols104 : FactorBlock 28 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols112 : FactorBlock 28 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols120 : FactorBlock 28 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols128 : FactorBlock 28 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028Cols136 : FactorBlock 28 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow028 : FactorRow 28 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow028Cols136
  refine factorColumnsStep 128 8 ?_ factorRow028Cols128
  refine factorColumnsStep 120 8 ?_ factorRow028Cols120
  refine factorColumnsStep 112 8 ?_ factorRow028Cols112
  refine factorColumnsStep 104 8 ?_ factorRow028Cols104
  refine factorColumnsStep 96 8 ?_ factorRow028Cols096
  refine factorColumnsStep 88 8 ?_ factorRow028Cols088
  refine factorColumnsStep 80 8 ?_ factorRow028Cols080
  refine factorColumnsStep 72 8 ?_ factorRow028Cols072
  refine factorColumnsStep 64 8 ?_ factorRow028Cols064
  refine factorColumnsStep 56 8 ?_ factorRow028Cols056
  refine factorColumnsStep 48 8 ?_ factorRow028Cols048
  refine factorColumnsStep 40 8 ?_ factorRow028Cols040
  refine factorColumnsStep 32 8 ?_ factorRow028Cols032
  refine factorColumnsStep 24 8 ?_ factorRow028Cols024
  refine factorColumnsStep 16 8 ?_ factorRow028Cols016
  refine factorColumnsStep 8 8 ?_ factorRow028Cols008
  refine factorColumnsStep 0 8 ?_ factorRow028Cols000
  exact factorColumnsEmpty 28

private theorem factorRow029Cols000 : FactorBlock 29 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols008 : FactorBlock 29 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols016 : FactorBlock 29 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols024 : FactorBlock 29 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols032 : FactorBlock 29 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols040 : FactorBlock 29 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols048 : FactorBlock 29 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols056 : FactorBlock 29 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols064 : FactorBlock 29 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols072 : FactorBlock 29 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols080 : FactorBlock 29 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols088 : FactorBlock 29 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols096 : FactorBlock 29 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols104 : FactorBlock 29 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols112 : FactorBlock 29 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols120 : FactorBlock 29 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols128 : FactorBlock 29 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029Cols136 : FactorBlock 29 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow029 : FactorRow 29 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow029Cols136
  refine factorColumnsStep 128 8 ?_ factorRow029Cols128
  refine factorColumnsStep 120 8 ?_ factorRow029Cols120
  refine factorColumnsStep 112 8 ?_ factorRow029Cols112
  refine factorColumnsStep 104 8 ?_ factorRow029Cols104
  refine factorColumnsStep 96 8 ?_ factorRow029Cols096
  refine factorColumnsStep 88 8 ?_ factorRow029Cols088
  refine factorColumnsStep 80 8 ?_ factorRow029Cols080
  refine factorColumnsStep 72 8 ?_ factorRow029Cols072
  refine factorColumnsStep 64 8 ?_ factorRow029Cols064
  refine factorColumnsStep 56 8 ?_ factorRow029Cols056
  refine factorColumnsStep 48 8 ?_ factorRow029Cols048
  refine factorColumnsStep 40 8 ?_ factorRow029Cols040
  refine factorColumnsStep 32 8 ?_ factorRow029Cols032
  refine factorColumnsStep 24 8 ?_ factorRow029Cols024
  refine factorColumnsStep 16 8 ?_ factorRow029Cols016
  refine factorColumnsStep 8 8 ?_ factorRow029Cols008
  refine factorColumnsStep 0 8 ?_ factorRow029Cols000
  exact factorColumnsEmpty 29

private theorem factorRow030Cols000 : FactorBlock 30 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols008 : FactorBlock 30 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols016 : FactorBlock 30 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols024 : FactorBlock 30 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols032 : FactorBlock 30 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols040 : FactorBlock 30 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols048 : FactorBlock 30 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols056 : FactorBlock 30 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols064 : FactorBlock 30 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols072 : FactorBlock 30 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols080 : FactorBlock 30 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols088 : FactorBlock 30 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols096 : FactorBlock 30 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols104 : FactorBlock 30 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols112 : FactorBlock 30 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols120 : FactorBlock 30 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols128 : FactorBlock 30 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030Cols136 : FactorBlock 30 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow030 : FactorRow 30 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow030Cols136
  refine factorColumnsStep 128 8 ?_ factorRow030Cols128
  refine factorColumnsStep 120 8 ?_ factorRow030Cols120
  refine factorColumnsStep 112 8 ?_ factorRow030Cols112
  refine factorColumnsStep 104 8 ?_ factorRow030Cols104
  refine factorColumnsStep 96 8 ?_ factorRow030Cols096
  refine factorColumnsStep 88 8 ?_ factorRow030Cols088
  refine factorColumnsStep 80 8 ?_ factorRow030Cols080
  refine factorColumnsStep 72 8 ?_ factorRow030Cols072
  refine factorColumnsStep 64 8 ?_ factorRow030Cols064
  refine factorColumnsStep 56 8 ?_ factorRow030Cols056
  refine factorColumnsStep 48 8 ?_ factorRow030Cols048
  refine factorColumnsStep 40 8 ?_ factorRow030Cols040
  refine factorColumnsStep 32 8 ?_ factorRow030Cols032
  refine factorColumnsStep 24 8 ?_ factorRow030Cols024
  refine factorColumnsStep 16 8 ?_ factorRow030Cols016
  refine factorColumnsStep 8 8 ?_ factorRow030Cols008
  refine factorColumnsStep 0 8 ?_ factorRow030Cols000
  exact factorColumnsEmpty 30

private theorem factorRow031Cols000 : FactorBlock 31 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols008 : FactorBlock 31 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols016 : FactorBlock 31 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols024 : FactorBlock 31 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols032 : FactorBlock 31 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols040 : FactorBlock 31 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols048 : FactorBlock 31 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols056 : FactorBlock 31 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols064 : FactorBlock 31 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols072 : FactorBlock 31 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols080 : FactorBlock 31 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols088 : FactorBlock 31 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols096 : FactorBlock 31 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols104 : FactorBlock 31 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols112 : FactorBlock 31 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols120 : FactorBlock 31 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols128 : FactorBlock 31 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031Cols136 : FactorBlock 31 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow031 : FactorRow 31 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow031Cols136
  refine factorColumnsStep 128 8 ?_ factorRow031Cols128
  refine factorColumnsStep 120 8 ?_ factorRow031Cols120
  refine factorColumnsStep 112 8 ?_ factorRow031Cols112
  refine factorColumnsStep 104 8 ?_ factorRow031Cols104
  refine factorColumnsStep 96 8 ?_ factorRow031Cols096
  refine factorColumnsStep 88 8 ?_ factorRow031Cols088
  refine factorColumnsStep 80 8 ?_ factorRow031Cols080
  refine factorColumnsStep 72 8 ?_ factorRow031Cols072
  refine factorColumnsStep 64 8 ?_ factorRow031Cols064
  refine factorColumnsStep 56 8 ?_ factorRow031Cols056
  refine factorColumnsStep 48 8 ?_ factorRow031Cols048
  refine factorColumnsStep 40 8 ?_ factorRow031Cols040
  refine factorColumnsStep 32 8 ?_ factorRow031Cols032
  refine factorColumnsStep 24 8 ?_ factorRow031Cols024
  refine factorColumnsStep 16 8 ?_ factorRow031Cols016
  refine factorColumnsStep 8 8 ?_ factorRow031Cols008
  refine factorColumnsStep 0 8 ?_ factorRow031Cols000
  exact factorColumnsEmpty 31

private theorem factorRow032Cols000 : FactorBlock 32 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols008 : FactorBlock 32 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols016 : FactorBlock 32 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols024 : FactorBlock 32 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols032 : FactorBlock 32 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols040 : FactorBlock 32 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols048 : FactorBlock 32 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols056 : FactorBlock 32 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols064 : FactorBlock 32 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols072 : FactorBlock 32 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols080 : FactorBlock 32 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols088 : FactorBlock 32 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols096 : FactorBlock 32 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols104 : FactorBlock 32 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols112 : FactorBlock 32 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols120 : FactorBlock 32 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols128 : FactorBlock 32 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032Cols136 : FactorBlock 32 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow032 : FactorRow 32 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow032Cols136
  refine factorColumnsStep 128 8 ?_ factorRow032Cols128
  refine factorColumnsStep 120 8 ?_ factorRow032Cols120
  refine factorColumnsStep 112 8 ?_ factorRow032Cols112
  refine factorColumnsStep 104 8 ?_ factorRow032Cols104
  refine factorColumnsStep 96 8 ?_ factorRow032Cols096
  refine factorColumnsStep 88 8 ?_ factorRow032Cols088
  refine factorColumnsStep 80 8 ?_ factorRow032Cols080
  refine factorColumnsStep 72 8 ?_ factorRow032Cols072
  refine factorColumnsStep 64 8 ?_ factorRow032Cols064
  refine factorColumnsStep 56 8 ?_ factorRow032Cols056
  refine factorColumnsStep 48 8 ?_ factorRow032Cols048
  refine factorColumnsStep 40 8 ?_ factorRow032Cols040
  refine factorColumnsStep 32 8 ?_ factorRow032Cols032
  refine factorColumnsStep 24 8 ?_ factorRow032Cols024
  refine factorColumnsStep 16 8 ?_ factorRow032Cols016
  refine factorColumnsStep 8 8 ?_ factorRow032Cols008
  refine factorColumnsStep 0 8 ?_ factorRow032Cols000
  exact factorColumnsEmpty 32

private theorem factorRow033Cols000 : FactorBlock 33 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols008 : FactorBlock 33 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols016 : FactorBlock 33 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols024 : FactorBlock 33 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols032 : FactorBlock 33 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols040 : FactorBlock 33 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols048 : FactorBlock 33 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols056 : FactorBlock 33 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols064 : FactorBlock 33 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols072 : FactorBlock 33 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols080 : FactorBlock 33 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols088 : FactorBlock 33 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols096 : FactorBlock 33 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols104 : FactorBlock 33 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols112 : FactorBlock 33 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols120 : FactorBlock 33 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols128 : FactorBlock 33 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033Cols136 : FactorBlock 33 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow033 : FactorRow 33 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow033Cols136
  refine factorColumnsStep 128 8 ?_ factorRow033Cols128
  refine factorColumnsStep 120 8 ?_ factorRow033Cols120
  refine factorColumnsStep 112 8 ?_ factorRow033Cols112
  refine factorColumnsStep 104 8 ?_ factorRow033Cols104
  refine factorColumnsStep 96 8 ?_ factorRow033Cols096
  refine factorColumnsStep 88 8 ?_ factorRow033Cols088
  refine factorColumnsStep 80 8 ?_ factorRow033Cols080
  refine factorColumnsStep 72 8 ?_ factorRow033Cols072
  refine factorColumnsStep 64 8 ?_ factorRow033Cols064
  refine factorColumnsStep 56 8 ?_ factorRow033Cols056
  refine factorColumnsStep 48 8 ?_ factorRow033Cols048
  refine factorColumnsStep 40 8 ?_ factorRow033Cols040
  refine factorColumnsStep 32 8 ?_ factorRow033Cols032
  refine factorColumnsStep 24 8 ?_ factorRow033Cols024
  refine factorColumnsStep 16 8 ?_ factorRow033Cols016
  refine factorColumnsStep 8 8 ?_ factorRow033Cols008
  refine factorColumnsStep 0 8 ?_ factorRow033Cols000
  exact factorColumnsEmpty 33

private theorem factorRow034Cols000 : FactorBlock 34 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols008 : FactorBlock 34 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols016 : FactorBlock 34 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols024 : FactorBlock 34 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols032 : FactorBlock 34 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols040 : FactorBlock 34 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols048 : FactorBlock 34 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols056 : FactorBlock 34 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols064 : FactorBlock 34 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols072 : FactorBlock 34 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols080 : FactorBlock 34 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols088 : FactorBlock 34 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols096 : FactorBlock 34 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols104 : FactorBlock 34 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols112 : FactorBlock 34 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols120 : FactorBlock 34 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols128 : FactorBlock 34 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034Cols136 : FactorBlock 34 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow034 : FactorRow 34 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow034Cols136
  refine factorColumnsStep 128 8 ?_ factorRow034Cols128
  refine factorColumnsStep 120 8 ?_ factorRow034Cols120
  refine factorColumnsStep 112 8 ?_ factorRow034Cols112
  refine factorColumnsStep 104 8 ?_ factorRow034Cols104
  refine factorColumnsStep 96 8 ?_ factorRow034Cols096
  refine factorColumnsStep 88 8 ?_ factorRow034Cols088
  refine factorColumnsStep 80 8 ?_ factorRow034Cols080
  refine factorColumnsStep 72 8 ?_ factorRow034Cols072
  refine factorColumnsStep 64 8 ?_ factorRow034Cols064
  refine factorColumnsStep 56 8 ?_ factorRow034Cols056
  refine factorColumnsStep 48 8 ?_ factorRow034Cols048
  refine factorColumnsStep 40 8 ?_ factorRow034Cols040
  refine factorColumnsStep 32 8 ?_ factorRow034Cols032
  refine factorColumnsStep 24 8 ?_ factorRow034Cols024
  refine factorColumnsStep 16 8 ?_ factorRow034Cols016
  refine factorColumnsStep 8 8 ?_ factorRow034Cols008
  refine factorColumnsStep 0 8 ?_ factorRow034Cols000
  exact factorColumnsEmpty 34

private theorem factorRow035Cols000 : FactorBlock 35 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols008 : FactorBlock 35 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols016 : FactorBlock 35 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols024 : FactorBlock 35 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols032 : FactorBlock 35 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols040 : FactorBlock 35 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols048 : FactorBlock 35 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols056 : FactorBlock 35 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols064 : FactorBlock 35 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols072 : FactorBlock 35 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols080 : FactorBlock 35 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols088 : FactorBlock 35 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols096 : FactorBlock 35 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols104 : FactorBlock 35 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols112 : FactorBlock 35 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols120 : FactorBlock 35 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols128 : FactorBlock 35 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035Cols136 : FactorBlock 35 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow035 : FactorRow 35 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow035Cols136
  refine factorColumnsStep 128 8 ?_ factorRow035Cols128
  refine factorColumnsStep 120 8 ?_ factorRow035Cols120
  refine factorColumnsStep 112 8 ?_ factorRow035Cols112
  refine factorColumnsStep 104 8 ?_ factorRow035Cols104
  refine factorColumnsStep 96 8 ?_ factorRow035Cols096
  refine factorColumnsStep 88 8 ?_ factorRow035Cols088
  refine factorColumnsStep 80 8 ?_ factorRow035Cols080
  refine factorColumnsStep 72 8 ?_ factorRow035Cols072
  refine factorColumnsStep 64 8 ?_ factorRow035Cols064
  refine factorColumnsStep 56 8 ?_ factorRow035Cols056
  refine factorColumnsStep 48 8 ?_ factorRow035Cols048
  refine factorColumnsStep 40 8 ?_ factorRow035Cols040
  refine factorColumnsStep 32 8 ?_ factorRow035Cols032
  refine factorColumnsStep 24 8 ?_ factorRow035Cols024
  refine factorColumnsStep 16 8 ?_ factorRow035Cols016
  refine factorColumnsStep 8 8 ?_ factorRow035Cols008
  refine factorColumnsStep 0 8 ?_ factorRow035Cols000
  exact factorColumnsEmpty 35

private theorem factorRow036Cols000 : FactorBlock 36 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols008 : FactorBlock 36 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols016 : FactorBlock 36 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols024 : FactorBlock 36 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols032 : FactorBlock 36 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols040 : FactorBlock 36 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols048 : FactorBlock 36 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols056 : FactorBlock 36 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols064 : FactorBlock 36 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols072 : FactorBlock 36 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols080 : FactorBlock 36 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols088 : FactorBlock 36 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols096 : FactorBlock 36 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols104 : FactorBlock 36 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols112 : FactorBlock 36 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols120 : FactorBlock 36 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols128 : FactorBlock 36 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036Cols136 : FactorBlock 36 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow036 : FactorRow 36 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow036Cols136
  refine factorColumnsStep 128 8 ?_ factorRow036Cols128
  refine factorColumnsStep 120 8 ?_ factorRow036Cols120
  refine factorColumnsStep 112 8 ?_ factorRow036Cols112
  refine factorColumnsStep 104 8 ?_ factorRow036Cols104
  refine factorColumnsStep 96 8 ?_ factorRow036Cols096
  refine factorColumnsStep 88 8 ?_ factorRow036Cols088
  refine factorColumnsStep 80 8 ?_ factorRow036Cols080
  refine factorColumnsStep 72 8 ?_ factorRow036Cols072
  refine factorColumnsStep 64 8 ?_ factorRow036Cols064
  refine factorColumnsStep 56 8 ?_ factorRow036Cols056
  refine factorColumnsStep 48 8 ?_ factorRow036Cols048
  refine factorColumnsStep 40 8 ?_ factorRow036Cols040
  refine factorColumnsStep 32 8 ?_ factorRow036Cols032
  refine factorColumnsStep 24 8 ?_ factorRow036Cols024
  refine factorColumnsStep 16 8 ?_ factorRow036Cols016
  refine factorColumnsStep 8 8 ?_ factorRow036Cols008
  refine factorColumnsStep 0 8 ?_ factorRow036Cols000
  exact factorColumnsEmpty 36

private theorem factorRow037Cols000 : FactorBlock 37 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols008 : FactorBlock 37 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols016 : FactorBlock 37 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols024 : FactorBlock 37 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols032 : FactorBlock 37 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols040 : FactorBlock 37 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols048 : FactorBlock 37 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols056 : FactorBlock 37 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols064 : FactorBlock 37 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols072 : FactorBlock 37 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols080 : FactorBlock 37 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols088 : FactorBlock 37 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols096 : FactorBlock 37 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols104 : FactorBlock 37 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols112 : FactorBlock 37 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols120 : FactorBlock 37 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols128 : FactorBlock 37 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037Cols136 : FactorBlock 37 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow037 : FactorRow 37 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow037Cols136
  refine factorColumnsStep 128 8 ?_ factorRow037Cols128
  refine factorColumnsStep 120 8 ?_ factorRow037Cols120
  refine factorColumnsStep 112 8 ?_ factorRow037Cols112
  refine factorColumnsStep 104 8 ?_ factorRow037Cols104
  refine factorColumnsStep 96 8 ?_ factorRow037Cols096
  refine factorColumnsStep 88 8 ?_ factorRow037Cols088
  refine factorColumnsStep 80 8 ?_ factorRow037Cols080
  refine factorColumnsStep 72 8 ?_ factorRow037Cols072
  refine factorColumnsStep 64 8 ?_ factorRow037Cols064
  refine factorColumnsStep 56 8 ?_ factorRow037Cols056
  refine factorColumnsStep 48 8 ?_ factorRow037Cols048
  refine factorColumnsStep 40 8 ?_ factorRow037Cols040
  refine factorColumnsStep 32 8 ?_ factorRow037Cols032
  refine factorColumnsStep 24 8 ?_ factorRow037Cols024
  refine factorColumnsStep 16 8 ?_ factorRow037Cols016
  refine factorColumnsStep 8 8 ?_ factorRow037Cols008
  refine factorColumnsStep 0 8 ?_ factorRow037Cols000
  exact factorColumnsEmpty 37

private theorem factorRow038Cols000 : FactorBlock 38 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols008 : FactorBlock 38 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols016 : FactorBlock 38 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols024 : FactorBlock 38 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols032 : FactorBlock 38 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols040 : FactorBlock 38 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols048 : FactorBlock 38 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols056 : FactorBlock 38 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols064 : FactorBlock 38 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols072 : FactorBlock 38 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols080 : FactorBlock 38 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols088 : FactorBlock 38 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols096 : FactorBlock 38 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols104 : FactorBlock 38 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols112 : FactorBlock 38 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols120 : FactorBlock 38 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols128 : FactorBlock 38 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038Cols136 : FactorBlock 38 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow038 : FactorRow 38 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow038Cols136
  refine factorColumnsStep 128 8 ?_ factorRow038Cols128
  refine factorColumnsStep 120 8 ?_ factorRow038Cols120
  refine factorColumnsStep 112 8 ?_ factorRow038Cols112
  refine factorColumnsStep 104 8 ?_ factorRow038Cols104
  refine factorColumnsStep 96 8 ?_ factorRow038Cols096
  refine factorColumnsStep 88 8 ?_ factorRow038Cols088
  refine factorColumnsStep 80 8 ?_ factorRow038Cols080
  refine factorColumnsStep 72 8 ?_ factorRow038Cols072
  refine factorColumnsStep 64 8 ?_ factorRow038Cols064
  refine factorColumnsStep 56 8 ?_ factorRow038Cols056
  refine factorColumnsStep 48 8 ?_ factorRow038Cols048
  refine factorColumnsStep 40 8 ?_ factorRow038Cols040
  refine factorColumnsStep 32 8 ?_ factorRow038Cols032
  refine factorColumnsStep 24 8 ?_ factorRow038Cols024
  refine factorColumnsStep 16 8 ?_ factorRow038Cols016
  refine factorColumnsStep 8 8 ?_ factorRow038Cols008
  refine factorColumnsStep 0 8 ?_ factorRow038Cols000
  exact factorColumnsEmpty 38

private theorem factorRow039Cols000 : FactorBlock 39 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols008 : FactorBlock 39 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols016 : FactorBlock 39 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols024 : FactorBlock 39 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols032 : FactorBlock 39 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols040 : FactorBlock 39 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols048 : FactorBlock 39 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols056 : FactorBlock 39 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols064 : FactorBlock 39 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols072 : FactorBlock 39 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols080 : FactorBlock 39 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols088 : FactorBlock 39 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols096 : FactorBlock 39 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols104 : FactorBlock 39 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols112 : FactorBlock 39 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols120 : FactorBlock 39 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols128 : FactorBlock 39 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039Cols136 : FactorBlock 39 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow039 : FactorRow 39 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow039Cols136
  refine factorColumnsStep 128 8 ?_ factorRow039Cols128
  refine factorColumnsStep 120 8 ?_ factorRow039Cols120
  refine factorColumnsStep 112 8 ?_ factorRow039Cols112
  refine factorColumnsStep 104 8 ?_ factorRow039Cols104
  refine factorColumnsStep 96 8 ?_ factorRow039Cols096
  refine factorColumnsStep 88 8 ?_ factorRow039Cols088
  refine factorColumnsStep 80 8 ?_ factorRow039Cols080
  refine factorColumnsStep 72 8 ?_ factorRow039Cols072
  refine factorColumnsStep 64 8 ?_ factorRow039Cols064
  refine factorColumnsStep 56 8 ?_ factorRow039Cols056
  refine factorColumnsStep 48 8 ?_ factorRow039Cols048
  refine factorColumnsStep 40 8 ?_ factorRow039Cols040
  refine factorColumnsStep 32 8 ?_ factorRow039Cols032
  refine factorColumnsStep 24 8 ?_ factorRow039Cols024
  refine factorColumnsStep 16 8 ?_ factorRow039Cols016
  refine factorColumnsStep 8 8 ?_ factorRow039Cols008
  refine factorColumnsStep 0 8 ?_ factorRow039Cols000
  exact factorColumnsEmpty 39

private theorem factorRow040Cols000 : FactorBlock 40 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols008 : FactorBlock 40 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols016 : FactorBlock 40 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols024 : FactorBlock 40 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols032 : FactorBlock 40 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols040 : FactorBlock 40 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols048 : FactorBlock 40 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols056 : FactorBlock 40 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols064 : FactorBlock 40 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols072 : FactorBlock 40 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols080 : FactorBlock 40 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols088 : FactorBlock 40 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols096 : FactorBlock 40 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols104 : FactorBlock 40 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols112 : FactorBlock 40 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols120 : FactorBlock 40 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols128 : FactorBlock 40 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040Cols136 : FactorBlock 40 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow040 : FactorRow 40 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow040Cols136
  refine factorColumnsStep 128 8 ?_ factorRow040Cols128
  refine factorColumnsStep 120 8 ?_ factorRow040Cols120
  refine factorColumnsStep 112 8 ?_ factorRow040Cols112
  refine factorColumnsStep 104 8 ?_ factorRow040Cols104
  refine factorColumnsStep 96 8 ?_ factorRow040Cols096
  refine factorColumnsStep 88 8 ?_ factorRow040Cols088
  refine factorColumnsStep 80 8 ?_ factorRow040Cols080
  refine factorColumnsStep 72 8 ?_ factorRow040Cols072
  refine factorColumnsStep 64 8 ?_ factorRow040Cols064
  refine factorColumnsStep 56 8 ?_ factorRow040Cols056
  refine factorColumnsStep 48 8 ?_ factorRow040Cols048
  refine factorColumnsStep 40 8 ?_ factorRow040Cols040
  refine factorColumnsStep 32 8 ?_ factorRow040Cols032
  refine factorColumnsStep 24 8 ?_ factorRow040Cols024
  refine factorColumnsStep 16 8 ?_ factorRow040Cols016
  refine factorColumnsStep 8 8 ?_ factorRow040Cols008
  refine factorColumnsStep 0 8 ?_ factorRow040Cols000
  exact factorColumnsEmpty 40

private theorem factorRow041Cols000 : FactorBlock 41 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols008 : FactorBlock 41 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols016 : FactorBlock 41 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols024 : FactorBlock 41 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols032 : FactorBlock 41 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols040 : FactorBlock 41 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols048 : FactorBlock 41 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols056 : FactorBlock 41 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols064 : FactorBlock 41 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols072 : FactorBlock 41 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols080 : FactorBlock 41 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols088 : FactorBlock 41 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols096 : FactorBlock 41 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols104 : FactorBlock 41 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols112 : FactorBlock 41 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols120 : FactorBlock 41 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols128 : FactorBlock 41 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041Cols136 : FactorBlock 41 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow041 : FactorRow 41 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow041Cols136
  refine factorColumnsStep 128 8 ?_ factorRow041Cols128
  refine factorColumnsStep 120 8 ?_ factorRow041Cols120
  refine factorColumnsStep 112 8 ?_ factorRow041Cols112
  refine factorColumnsStep 104 8 ?_ factorRow041Cols104
  refine factorColumnsStep 96 8 ?_ factorRow041Cols096
  refine factorColumnsStep 88 8 ?_ factorRow041Cols088
  refine factorColumnsStep 80 8 ?_ factorRow041Cols080
  refine factorColumnsStep 72 8 ?_ factorRow041Cols072
  refine factorColumnsStep 64 8 ?_ factorRow041Cols064
  refine factorColumnsStep 56 8 ?_ factorRow041Cols056
  refine factorColumnsStep 48 8 ?_ factorRow041Cols048
  refine factorColumnsStep 40 8 ?_ factorRow041Cols040
  refine factorColumnsStep 32 8 ?_ factorRow041Cols032
  refine factorColumnsStep 24 8 ?_ factorRow041Cols024
  refine factorColumnsStep 16 8 ?_ factorRow041Cols016
  refine factorColumnsStep 8 8 ?_ factorRow041Cols008
  refine factorColumnsStep 0 8 ?_ factorRow041Cols000
  exact factorColumnsEmpty 41

private theorem factorRow042Cols000 : FactorBlock 42 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols008 : FactorBlock 42 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols016 : FactorBlock 42 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols024 : FactorBlock 42 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols032 : FactorBlock 42 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols040 : FactorBlock 42 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols048 : FactorBlock 42 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols056 : FactorBlock 42 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols064 : FactorBlock 42 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols072 : FactorBlock 42 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols080 : FactorBlock 42 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols088 : FactorBlock 42 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols096 : FactorBlock 42 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols104 : FactorBlock 42 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols112 : FactorBlock 42 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols120 : FactorBlock 42 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols128 : FactorBlock 42 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042Cols136 : FactorBlock 42 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow042 : FactorRow 42 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow042Cols136
  refine factorColumnsStep 128 8 ?_ factorRow042Cols128
  refine factorColumnsStep 120 8 ?_ factorRow042Cols120
  refine factorColumnsStep 112 8 ?_ factorRow042Cols112
  refine factorColumnsStep 104 8 ?_ factorRow042Cols104
  refine factorColumnsStep 96 8 ?_ factorRow042Cols096
  refine factorColumnsStep 88 8 ?_ factorRow042Cols088
  refine factorColumnsStep 80 8 ?_ factorRow042Cols080
  refine factorColumnsStep 72 8 ?_ factorRow042Cols072
  refine factorColumnsStep 64 8 ?_ factorRow042Cols064
  refine factorColumnsStep 56 8 ?_ factorRow042Cols056
  refine factorColumnsStep 48 8 ?_ factorRow042Cols048
  refine factorColumnsStep 40 8 ?_ factorRow042Cols040
  refine factorColumnsStep 32 8 ?_ factorRow042Cols032
  refine factorColumnsStep 24 8 ?_ factorRow042Cols024
  refine factorColumnsStep 16 8 ?_ factorRow042Cols016
  refine factorColumnsStep 8 8 ?_ factorRow042Cols008
  refine factorColumnsStep 0 8 ?_ factorRow042Cols000
  exact factorColumnsEmpty 42

private theorem factorRow043Cols000 : FactorBlock 43 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols008 : FactorBlock 43 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols016 : FactorBlock 43 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols024 : FactorBlock 43 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols032 : FactorBlock 43 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols040 : FactorBlock 43 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols048 : FactorBlock 43 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols056 : FactorBlock 43 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols064 : FactorBlock 43 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols072 : FactorBlock 43 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols080 : FactorBlock 43 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols088 : FactorBlock 43 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols096 : FactorBlock 43 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols104 : FactorBlock 43 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols112 : FactorBlock 43 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols120 : FactorBlock 43 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols128 : FactorBlock 43 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043Cols136 : FactorBlock 43 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow043 : FactorRow 43 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow043Cols136
  refine factorColumnsStep 128 8 ?_ factorRow043Cols128
  refine factorColumnsStep 120 8 ?_ factorRow043Cols120
  refine factorColumnsStep 112 8 ?_ factorRow043Cols112
  refine factorColumnsStep 104 8 ?_ factorRow043Cols104
  refine factorColumnsStep 96 8 ?_ factorRow043Cols096
  refine factorColumnsStep 88 8 ?_ factorRow043Cols088
  refine factorColumnsStep 80 8 ?_ factorRow043Cols080
  refine factorColumnsStep 72 8 ?_ factorRow043Cols072
  refine factorColumnsStep 64 8 ?_ factorRow043Cols064
  refine factorColumnsStep 56 8 ?_ factorRow043Cols056
  refine factorColumnsStep 48 8 ?_ factorRow043Cols048
  refine factorColumnsStep 40 8 ?_ factorRow043Cols040
  refine factorColumnsStep 32 8 ?_ factorRow043Cols032
  refine factorColumnsStep 24 8 ?_ factorRow043Cols024
  refine factorColumnsStep 16 8 ?_ factorRow043Cols016
  refine factorColumnsStep 8 8 ?_ factorRow043Cols008
  refine factorColumnsStep 0 8 ?_ factorRow043Cols000
  exact factorColumnsEmpty 43

private theorem factorRow044Cols000 : FactorBlock 44 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols008 : FactorBlock 44 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols016 : FactorBlock 44 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols024 : FactorBlock 44 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols032 : FactorBlock 44 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols040 : FactorBlock 44 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols048 : FactorBlock 44 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols056 : FactorBlock 44 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols064 : FactorBlock 44 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols072 : FactorBlock 44 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols080 : FactorBlock 44 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols088 : FactorBlock 44 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols096 : FactorBlock 44 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols104 : FactorBlock 44 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols112 : FactorBlock 44 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols120 : FactorBlock 44 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols128 : FactorBlock 44 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044Cols136 : FactorBlock 44 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow044 : FactorRow 44 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow044Cols136
  refine factorColumnsStep 128 8 ?_ factorRow044Cols128
  refine factorColumnsStep 120 8 ?_ factorRow044Cols120
  refine factorColumnsStep 112 8 ?_ factorRow044Cols112
  refine factorColumnsStep 104 8 ?_ factorRow044Cols104
  refine factorColumnsStep 96 8 ?_ factorRow044Cols096
  refine factorColumnsStep 88 8 ?_ factorRow044Cols088
  refine factorColumnsStep 80 8 ?_ factorRow044Cols080
  refine factorColumnsStep 72 8 ?_ factorRow044Cols072
  refine factorColumnsStep 64 8 ?_ factorRow044Cols064
  refine factorColumnsStep 56 8 ?_ factorRow044Cols056
  refine factorColumnsStep 48 8 ?_ factorRow044Cols048
  refine factorColumnsStep 40 8 ?_ factorRow044Cols040
  refine factorColumnsStep 32 8 ?_ factorRow044Cols032
  refine factorColumnsStep 24 8 ?_ factorRow044Cols024
  refine factorColumnsStep 16 8 ?_ factorRow044Cols016
  refine factorColumnsStep 8 8 ?_ factorRow044Cols008
  refine factorColumnsStep 0 8 ?_ factorRow044Cols000
  exact factorColumnsEmpty 44

private theorem factorRow045Cols000 : FactorBlock 45 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols008 : FactorBlock 45 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols016 : FactorBlock 45 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols024 : FactorBlock 45 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols032 : FactorBlock 45 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols040 : FactorBlock 45 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols048 : FactorBlock 45 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols056 : FactorBlock 45 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols064 : FactorBlock 45 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols072 : FactorBlock 45 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols080 : FactorBlock 45 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols088 : FactorBlock 45 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols096 : FactorBlock 45 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols104 : FactorBlock 45 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols112 : FactorBlock 45 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols120 : FactorBlock 45 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols128 : FactorBlock 45 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045Cols136 : FactorBlock 45 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow045 : FactorRow 45 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow045Cols136
  refine factorColumnsStep 128 8 ?_ factorRow045Cols128
  refine factorColumnsStep 120 8 ?_ factorRow045Cols120
  refine factorColumnsStep 112 8 ?_ factorRow045Cols112
  refine factorColumnsStep 104 8 ?_ factorRow045Cols104
  refine factorColumnsStep 96 8 ?_ factorRow045Cols096
  refine factorColumnsStep 88 8 ?_ factorRow045Cols088
  refine factorColumnsStep 80 8 ?_ factorRow045Cols080
  refine factorColumnsStep 72 8 ?_ factorRow045Cols072
  refine factorColumnsStep 64 8 ?_ factorRow045Cols064
  refine factorColumnsStep 56 8 ?_ factorRow045Cols056
  refine factorColumnsStep 48 8 ?_ factorRow045Cols048
  refine factorColumnsStep 40 8 ?_ factorRow045Cols040
  refine factorColumnsStep 32 8 ?_ factorRow045Cols032
  refine factorColumnsStep 24 8 ?_ factorRow045Cols024
  refine factorColumnsStep 16 8 ?_ factorRow045Cols016
  refine factorColumnsStep 8 8 ?_ factorRow045Cols008
  refine factorColumnsStep 0 8 ?_ factorRow045Cols000
  exact factorColumnsEmpty 45

private theorem factorRow046Cols000 : FactorBlock 46 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols008 : FactorBlock 46 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols016 : FactorBlock 46 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols024 : FactorBlock 46 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols032 : FactorBlock 46 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols040 : FactorBlock 46 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols048 : FactorBlock 46 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols056 : FactorBlock 46 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols064 : FactorBlock 46 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols072 : FactorBlock 46 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols080 : FactorBlock 46 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols088 : FactorBlock 46 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols096 : FactorBlock 46 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols104 : FactorBlock 46 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols112 : FactorBlock 46 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols120 : FactorBlock 46 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols128 : FactorBlock 46 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046Cols136 : FactorBlock 46 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow046 : FactorRow 46 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow046Cols136
  refine factorColumnsStep 128 8 ?_ factorRow046Cols128
  refine factorColumnsStep 120 8 ?_ factorRow046Cols120
  refine factorColumnsStep 112 8 ?_ factorRow046Cols112
  refine factorColumnsStep 104 8 ?_ factorRow046Cols104
  refine factorColumnsStep 96 8 ?_ factorRow046Cols096
  refine factorColumnsStep 88 8 ?_ factorRow046Cols088
  refine factorColumnsStep 80 8 ?_ factorRow046Cols080
  refine factorColumnsStep 72 8 ?_ factorRow046Cols072
  refine factorColumnsStep 64 8 ?_ factorRow046Cols064
  refine factorColumnsStep 56 8 ?_ factorRow046Cols056
  refine factorColumnsStep 48 8 ?_ factorRow046Cols048
  refine factorColumnsStep 40 8 ?_ factorRow046Cols040
  refine factorColumnsStep 32 8 ?_ factorRow046Cols032
  refine factorColumnsStep 24 8 ?_ factorRow046Cols024
  refine factorColumnsStep 16 8 ?_ factorRow046Cols016
  refine factorColumnsStep 8 8 ?_ factorRow046Cols008
  refine factorColumnsStep 0 8 ?_ factorRow046Cols000
  exact factorColumnsEmpty 46

private theorem factorRow047Cols000 : FactorBlock 47 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols008 : FactorBlock 47 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols016 : FactorBlock 47 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols024 : FactorBlock 47 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols032 : FactorBlock 47 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols040 : FactorBlock 47 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols048 : FactorBlock 47 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols056 : FactorBlock 47 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols064 : FactorBlock 47 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols072 : FactorBlock 47 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols080 : FactorBlock 47 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols088 : FactorBlock 47 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols096 : FactorBlock 47 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols104 : FactorBlock 47 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols112 : FactorBlock 47 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols120 : FactorBlock 47 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols128 : FactorBlock 47 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047Cols136 : FactorBlock 47 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow047 : FactorRow 47 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow047Cols136
  refine factorColumnsStep 128 8 ?_ factorRow047Cols128
  refine factorColumnsStep 120 8 ?_ factorRow047Cols120
  refine factorColumnsStep 112 8 ?_ factorRow047Cols112
  refine factorColumnsStep 104 8 ?_ factorRow047Cols104
  refine factorColumnsStep 96 8 ?_ factorRow047Cols096
  refine factorColumnsStep 88 8 ?_ factorRow047Cols088
  refine factorColumnsStep 80 8 ?_ factorRow047Cols080
  refine factorColumnsStep 72 8 ?_ factorRow047Cols072
  refine factorColumnsStep 64 8 ?_ factorRow047Cols064
  refine factorColumnsStep 56 8 ?_ factorRow047Cols056
  refine factorColumnsStep 48 8 ?_ factorRow047Cols048
  refine factorColumnsStep 40 8 ?_ factorRow047Cols040
  refine factorColumnsStep 32 8 ?_ factorRow047Cols032
  refine factorColumnsStep 24 8 ?_ factorRow047Cols024
  refine factorColumnsStep 16 8 ?_ factorRow047Cols016
  refine factorColumnsStep 8 8 ?_ factorRow047Cols008
  refine factorColumnsStep 0 8 ?_ factorRow047Cols000
  exact factorColumnsEmpty 47

private theorem factorRow048Cols000 : FactorBlock 48 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols008 : FactorBlock 48 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols016 : FactorBlock 48 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols024 : FactorBlock 48 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols032 : FactorBlock 48 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols040 : FactorBlock 48 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols048 : FactorBlock 48 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols056 : FactorBlock 48 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols064 : FactorBlock 48 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols072 : FactorBlock 48 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols080 : FactorBlock 48 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols088 : FactorBlock 48 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols096 : FactorBlock 48 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols104 : FactorBlock 48 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols112 : FactorBlock 48 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols120 : FactorBlock 48 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols128 : FactorBlock 48 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048Cols136 : FactorBlock 48 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow048 : FactorRow 48 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow048Cols136
  refine factorColumnsStep 128 8 ?_ factorRow048Cols128
  refine factorColumnsStep 120 8 ?_ factorRow048Cols120
  refine factorColumnsStep 112 8 ?_ factorRow048Cols112
  refine factorColumnsStep 104 8 ?_ factorRow048Cols104
  refine factorColumnsStep 96 8 ?_ factorRow048Cols096
  refine factorColumnsStep 88 8 ?_ factorRow048Cols088
  refine factorColumnsStep 80 8 ?_ factorRow048Cols080
  refine factorColumnsStep 72 8 ?_ factorRow048Cols072
  refine factorColumnsStep 64 8 ?_ factorRow048Cols064
  refine factorColumnsStep 56 8 ?_ factorRow048Cols056
  refine factorColumnsStep 48 8 ?_ factorRow048Cols048
  refine factorColumnsStep 40 8 ?_ factorRow048Cols040
  refine factorColumnsStep 32 8 ?_ factorRow048Cols032
  refine factorColumnsStep 24 8 ?_ factorRow048Cols024
  refine factorColumnsStep 16 8 ?_ factorRow048Cols016
  refine factorColumnsStep 8 8 ?_ factorRow048Cols008
  refine factorColumnsStep 0 8 ?_ factorRow048Cols000
  exact factorColumnsEmpty 48

private theorem factorRow049Cols000 : FactorBlock 49 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols008 : FactorBlock 49 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols016 : FactorBlock 49 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols024 : FactorBlock 49 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols032 : FactorBlock 49 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols040 : FactorBlock 49 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols048 : FactorBlock 49 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols056 : FactorBlock 49 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols064 : FactorBlock 49 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols072 : FactorBlock 49 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols080 : FactorBlock 49 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols088 : FactorBlock 49 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols096 : FactorBlock 49 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols104 : FactorBlock 49 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols112 : FactorBlock 49 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols120 : FactorBlock 49 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols128 : FactorBlock 49 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049Cols136 : FactorBlock 49 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow049 : FactorRow 49 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow049Cols136
  refine factorColumnsStep 128 8 ?_ factorRow049Cols128
  refine factorColumnsStep 120 8 ?_ factorRow049Cols120
  refine factorColumnsStep 112 8 ?_ factorRow049Cols112
  refine factorColumnsStep 104 8 ?_ factorRow049Cols104
  refine factorColumnsStep 96 8 ?_ factorRow049Cols096
  refine factorColumnsStep 88 8 ?_ factorRow049Cols088
  refine factorColumnsStep 80 8 ?_ factorRow049Cols080
  refine factorColumnsStep 72 8 ?_ factorRow049Cols072
  refine factorColumnsStep 64 8 ?_ factorRow049Cols064
  refine factorColumnsStep 56 8 ?_ factorRow049Cols056
  refine factorColumnsStep 48 8 ?_ factorRow049Cols048
  refine factorColumnsStep 40 8 ?_ factorRow049Cols040
  refine factorColumnsStep 32 8 ?_ factorRow049Cols032
  refine factorColumnsStep 24 8 ?_ factorRow049Cols024
  refine factorColumnsStep 16 8 ?_ factorRow049Cols016
  refine factorColumnsStep 8 8 ?_ factorRow049Cols008
  refine factorColumnsStep 0 8 ?_ factorRow049Cols000
  exact factorColumnsEmpty 49

private theorem factorRow050Cols000 : FactorBlock 50 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols008 : FactorBlock 50 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols016 : FactorBlock 50 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols024 : FactorBlock 50 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols032 : FactorBlock 50 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols040 : FactorBlock 50 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols048 : FactorBlock 50 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols056 : FactorBlock 50 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols064 : FactorBlock 50 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols072 : FactorBlock 50 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols080 : FactorBlock 50 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols088 : FactorBlock 50 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols096 : FactorBlock 50 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols104 : FactorBlock 50 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols112 : FactorBlock 50 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols120 : FactorBlock 50 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols128 : FactorBlock 50 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050Cols136 : FactorBlock 50 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow050 : FactorRow 50 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow050Cols136
  refine factorColumnsStep 128 8 ?_ factorRow050Cols128
  refine factorColumnsStep 120 8 ?_ factorRow050Cols120
  refine factorColumnsStep 112 8 ?_ factorRow050Cols112
  refine factorColumnsStep 104 8 ?_ factorRow050Cols104
  refine factorColumnsStep 96 8 ?_ factorRow050Cols096
  refine factorColumnsStep 88 8 ?_ factorRow050Cols088
  refine factorColumnsStep 80 8 ?_ factorRow050Cols080
  refine factorColumnsStep 72 8 ?_ factorRow050Cols072
  refine factorColumnsStep 64 8 ?_ factorRow050Cols064
  refine factorColumnsStep 56 8 ?_ factorRow050Cols056
  refine factorColumnsStep 48 8 ?_ factorRow050Cols048
  refine factorColumnsStep 40 8 ?_ factorRow050Cols040
  refine factorColumnsStep 32 8 ?_ factorRow050Cols032
  refine factorColumnsStep 24 8 ?_ factorRow050Cols024
  refine factorColumnsStep 16 8 ?_ factorRow050Cols016
  refine factorColumnsStep 8 8 ?_ factorRow050Cols008
  refine factorColumnsStep 0 8 ?_ factorRow050Cols000
  exact factorColumnsEmpty 50

private theorem factorRow051Cols000 : FactorBlock 51 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols008 : FactorBlock 51 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols016 : FactorBlock 51 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols024 : FactorBlock 51 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols032 : FactorBlock 51 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols040 : FactorBlock 51 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols048 : FactorBlock 51 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols056 : FactorBlock 51 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols064 : FactorBlock 51 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols072 : FactorBlock 51 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols080 : FactorBlock 51 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols088 : FactorBlock 51 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols096 : FactorBlock 51 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols104 : FactorBlock 51 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols112 : FactorBlock 51 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols120 : FactorBlock 51 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols128 : FactorBlock 51 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051Cols136 : FactorBlock 51 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow051 : FactorRow 51 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow051Cols136
  refine factorColumnsStep 128 8 ?_ factorRow051Cols128
  refine factorColumnsStep 120 8 ?_ factorRow051Cols120
  refine factorColumnsStep 112 8 ?_ factorRow051Cols112
  refine factorColumnsStep 104 8 ?_ factorRow051Cols104
  refine factorColumnsStep 96 8 ?_ factorRow051Cols096
  refine factorColumnsStep 88 8 ?_ factorRow051Cols088
  refine factorColumnsStep 80 8 ?_ factorRow051Cols080
  refine factorColumnsStep 72 8 ?_ factorRow051Cols072
  refine factorColumnsStep 64 8 ?_ factorRow051Cols064
  refine factorColumnsStep 56 8 ?_ factorRow051Cols056
  refine factorColumnsStep 48 8 ?_ factorRow051Cols048
  refine factorColumnsStep 40 8 ?_ factorRow051Cols040
  refine factorColumnsStep 32 8 ?_ factorRow051Cols032
  refine factorColumnsStep 24 8 ?_ factorRow051Cols024
  refine factorColumnsStep 16 8 ?_ factorRow051Cols016
  refine factorColumnsStep 8 8 ?_ factorRow051Cols008
  refine factorColumnsStep 0 8 ?_ factorRow051Cols000
  exact factorColumnsEmpty 51

private theorem factorRow052Cols000 : FactorBlock 52 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols008 : FactorBlock 52 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols016 : FactorBlock 52 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols024 : FactorBlock 52 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols032 : FactorBlock 52 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols040 : FactorBlock 52 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols048 : FactorBlock 52 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols056 : FactorBlock 52 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols064 : FactorBlock 52 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols072 : FactorBlock 52 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols080 : FactorBlock 52 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols088 : FactorBlock 52 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols096 : FactorBlock 52 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols104 : FactorBlock 52 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols112 : FactorBlock 52 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols120 : FactorBlock 52 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols128 : FactorBlock 52 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052Cols136 : FactorBlock 52 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow052 : FactorRow 52 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow052Cols136
  refine factorColumnsStep 128 8 ?_ factorRow052Cols128
  refine factorColumnsStep 120 8 ?_ factorRow052Cols120
  refine factorColumnsStep 112 8 ?_ factorRow052Cols112
  refine factorColumnsStep 104 8 ?_ factorRow052Cols104
  refine factorColumnsStep 96 8 ?_ factorRow052Cols096
  refine factorColumnsStep 88 8 ?_ factorRow052Cols088
  refine factorColumnsStep 80 8 ?_ factorRow052Cols080
  refine factorColumnsStep 72 8 ?_ factorRow052Cols072
  refine factorColumnsStep 64 8 ?_ factorRow052Cols064
  refine factorColumnsStep 56 8 ?_ factorRow052Cols056
  refine factorColumnsStep 48 8 ?_ factorRow052Cols048
  refine factorColumnsStep 40 8 ?_ factorRow052Cols040
  refine factorColumnsStep 32 8 ?_ factorRow052Cols032
  refine factorColumnsStep 24 8 ?_ factorRow052Cols024
  refine factorColumnsStep 16 8 ?_ factorRow052Cols016
  refine factorColumnsStep 8 8 ?_ factorRow052Cols008
  refine factorColumnsStep 0 8 ?_ factorRow052Cols000
  exact factorColumnsEmpty 52

private theorem factorRow053Cols000 : FactorBlock 53 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols008 : FactorBlock 53 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols016 : FactorBlock 53 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols024 : FactorBlock 53 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols032 : FactorBlock 53 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols040 : FactorBlock 53 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols048 : FactorBlock 53 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols056 : FactorBlock 53 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols064 : FactorBlock 53 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols072 : FactorBlock 53 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols080 : FactorBlock 53 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols088 : FactorBlock 53 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols096 : FactorBlock 53 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols104 : FactorBlock 53 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols112 : FactorBlock 53 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols120 : FactorBlock 53 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols128 : FactorBlock 53 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053Cols136 : FactorBlock 53 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow053 : FactorRow 53 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow053Cols136
  refine factorColumnsStep 128 8 ?_ factorRow053Cols128
  refine factorColumnsStep 120 8 ?_ factorRow053Cols120
  refine factorColumnsStep 112 8 ?_ factorRow053Cols112
  refine factorColumnsStep 104 8 ?_ factorRow053Cols104
  refine factorColumnsStep 96 8 ?_ factorRow053Cols096
  refine factorColumnsStep 88 8 ?_ factorRow053Cols088
  refine factorColumnsStep 80 8 ?_ factorRow053Cols080
  refine factorColumnsStep 72 8 ?_ factorRow053Cols072
  refine factorColumnsStep 64 8 ?_ factorRow053Cols064
  refine factorColumnsStep 56 8 ?_ factorRow053Cols056
  refine factorColumnsStep 48 8 ?_ factorRow053Cols048
  refine factorColumnsStep 40 8 ?_ factorRow053Cols040
  refine factorColumnsStep 32 8 ?_ factorRow053Cols032
  refine factorColumnsStep 24 8 ?_ factorRow053Cols024
  refine factorColumnsStep 16 8 ?_ factorRow053Cols016
  refine factorColumnsStep 8 8 ?_ factorRow053Cols008
  refine factorColumnsStep 0 8 ?_ factorRow053Cols000
  exact factorColumnsEmpty 53

private theorem factorRow054Cols000 : FactorBlock 54 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols008 : FactorBlock 54 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols016 : FactorBlock 54 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols024 : FactorBlock 54 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols032 : FactorBlock 54 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols040 : FactorBlock 54 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols048 : FactorBlock 54 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols056 : FactorBlock 54 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols064 : FactorBlock 54 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols072 : FactorBlock 54 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols080 : FactorBlock 54 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols088 : FactorBlock 54 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols096 : FactorBlock 54 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols104 : FactorBlock 54 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols112 : FactorBlock 54 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols120 : FactorBlock 54 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols128 : FactorBlock 54 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054Cols136 : FactorBlock 54 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow054 : FactorRow 54 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow054Cols136
  refine factorColumnsStep 128 8 ?_ factorRow054Cols128
  refine factorColumnsStep 120 8 ?_ factorRow054Cols120
  refine factorColumnsStep 112 8 ?_ factorRow054Cols112
  refine factorColumnsStep 104 8 ?_ factorRow054Cols104
  refine factorColumnsStep 96 8 ?_ factorRow054Cols096
  refine factorColumnsStep 88 8 ?_ factorRow054Cols088
  refine factorColumnsStep 80 8 ?_ factorRow054Cols080
  refine factorColumnsStep 72 8 ?_ factorRow054Cols072
  refine factorColumnsStep 64 8 ?_ factorRow054Cols064
  refine factorColumnsStep 56 8 ?_ factorRow054Cols056
  refine factorColumnsStep 48 8 ?_ factorRow054Cols048
  refine factorColumnsStep 40 8 ?_ factorRow054Cols040
  refine factorColumnsStep 32 8 ?_ factorRow054Cols032
  refine factorColumnsStep 24 8 ?_ factorRow054Cols024
  refine factorColumnsStep 16 8 ?_ factorRow054Cols016
  refine factorColumnsStep 8 8 ?_ factorRow054Cols008
  refine factorColumnsStep 0 8 ?_ factorRow054Cols000
  exact factorColumnsEmpty 54

private theorem factorRow055Cols000 : FactorBlock 55 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols008 : FactorBlock 55 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols016 : FactorBlock 55 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols024 : FactorBlock 55 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols032 : FactorBlock 55 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols040 : FactorBlock 55 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols048 : FactorBlock 55 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols056 : FactorBlock 55 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols064 : FactorBlock 55 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols072 : FactorBlock 55 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols080 : FactorBlock 55 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols088 : FactorBlock 55 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols096 : FactorBlock 55 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols104 : FactorBlock 55 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols112 : FactorBlock 55 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols120 : FactorBlock 55 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols128 : FactorBlock 55 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055Cols136 : FactorBlock 55 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow055 : FactorRow 55 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow055Cols136
  refine factorColumnsStep 128 8 ?_ factorRow055Cols128
  refine factorColumnsStep 120 8 ?_ factorRow055Cols120
  refine factorColumnsStep 112 8 ?_ factorRow055Cols112
  refine factorColumnsStep 104 8 ?_ factorRow055Cols104
  refine factorColumnsStep 96 8 ?_ factorRow055Cols096
  refine factorColumnsStep 88 8 ?_ factorRow055Cols088
  refine factorColumnsStep 80 8 ?_ factorRow055Cols080
  refine factorColumnsStep 72 8 ?_ factorRow055Cols072
  refine factorColumnsStep 64 8 ?_ factorRow055Cols064
  refine factorColumnsStep 56 8 ?_ factorRow055Cols056
  refine factorColumnsStep 48 8 ?_ factorRow055Cols048
  refine factorColumnsStep 40 8 ?_ factorRow055Cols040
  refine factorColumnsStep 32 8 ?_ factorRow055Cols032
  refine factorColumnsStep 24 8 ?_ factorRow055Cols024
  refine factorColumnsStep 16 8 ?_ factorRow055Cols016
  refine factorColumnsStep 8 8 ?_ factorRow055Cols008
  refine factorColumnsStep 0 8 ?_ factorRow055Cols000
  exact factorColumnsEmpty 55

private theorem factorRow056Cols000 : FactorBlock 56 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols008 : FactorBlock 56 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols016 : FactorBlock 56 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols024 : FactorBlock 56 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols032 : FactorBlock 56 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols040 : FactorBlock 56 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols048 : FactorBlock 56 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols056 : FactorBlock 56 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols064 : FactorBlock 56 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols072 : FactorBlock 56 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols080 : FactorBlock 56 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols088 : FactorBlock 56 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols096 : FactorBlock 56 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols104 : FactorBlock 56 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols112 : FactorBlock 56 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols120 : FactorBlock 56 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols128 : FactorBlock 56 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056Cols136 : FactorBlock 56 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow056 : FactorRow 56 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow056Cols136
  refine factorColumnsStep 128 8 ?_ factorRow056Cols128
  refine factorColumnsStep 120 8 ?_ factorRow056Cols120
  refine factorColumnsStep 112 8 ?_ factorRow056Cols112
  refine factorColumnsStep 104 8 ?_ factorRow056Cols104
  refine factorColumnsStep 96 8 ?_ factorRow056Cols096
  refine factorColumnsStep 88 8 ?_ factorRow056Cols088
  refine factorColumnsStep 80 8 ?_ factorRow056Cols080
  refine factorColumnsStep 72 8 ?_ factorRow056Cols072
  refine factorColumnsStep 64 8 ?_ factorRow056Cols064
  refine factorColumnsStep 56 8 ?_ factorRow056Cols056
  refine factorColumnsStep 48 8 ?_ factorRow056Cols048
  refine factorColumnsStep 40 8 ?_ factorRow056Cols040
  refine factorColumnsStep 32 8 ?_ factorRow056Cols032
  refine factorColumnsStep 24 8 ?_ factorRow056Cols024
  refine factorColumnsStep 16 8 ?_ factorRow056Cols016
  refine factorColumnsStep 8 8 ?_ factorRow056Cols008
  refine factorColumnsStep 0 8 ?_ factorRow056Cols000
  exact factorColumnsEmpty 56

private theorem factorRow057Cols000 : FactorBlock 57 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols008 : FactorBlock 57 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols016 : FactorBlock 57 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols024 : FactorBlock 57 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols032 : FactorBlock 57 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols040 : FactorBlock 57 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols048 : FactorBlock 57 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols056 : FactorBlock 57 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols064 : FactorBlock 57 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols072 : FactorBlock 57 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols080 : FactorBlock 57 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols088 : FactorBlock 57 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols096 : FactorBlock 57 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols104 : FactorBlock 57 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols112 : FactorBlock 57 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols120 : FactorBlock 57 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols128 : FactorBlock 57 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057Cols136 : FactorBlock 57 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow057 : FactorRow 57 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow057Cols136
  refine factorColumnsStep 128 8 ?_ factorRow057Cols128
  refine factorColumnsStep 120 8 ?_ factorRow057Cols120
  refine factorColumnsStep 112 8 ?_ factorRow057Cols112
  refine factorColumnsStep 104 8 ?_ factorRow057Cols104
  refine factorColumnsStep 96 8 ?_ factorRow057Cols096
  refine factorColumnsStep 88 8 ?_ factorRow057Cols088
  refine factorColumnsStep 80 8 ?_ factorRow057Cols080
  refine factorColumnsStep 72 8 ?_ factorRow057Cols072
  refine factorColumnsStep 64 8 ?_ factorRow057Cols064
  refine factorColumnsStep 56 8 ?_ factorRow057Cols056
  refine factorColumnsStep 48 8 ?_ factorRow057Cols048
  refine factorColumnsStep 40 8 ?_ factorRow057Cols040
  refine factorColumnsStep 32 8 ?_ factorRow057Cols032
  refine factorColumnsStep 24 8 ?_ factorRow057Cols024
  refine factorColumnsStep 16 8 ?_ factorRow057Cols016
  refine factorColumnsStep 8 8 ?_ factorRow057Cols008
  refine factorColumnsStep 0 8 ?_ factorRow057Cols000
  exact factorColumnsEmpty 57

private theorem factorRow058Cols000 : FactorBlock 58 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols008 : FactorBlock 58 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols016 : FactorBlock 58 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols024 : FactorBlock 58 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols032 : FactorBlock 58 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols040 : FactorBlock 58 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols048 : FactorBlock 58 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols056 : FactorBlock 58 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols064 : FactorBlock 58 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols072 : FactorBlock 58 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols080 : FactorBlock 58 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols088 : FactorBlock 58 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols096 : FactorBlock 58 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols104 : FactorBlock 58 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols112 : FactorBlock 58 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols120 : FactorBlock 58 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols128 : FactorBlock 58 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058Cols136 : FactorBlock 58 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow058 : FactorRow 58 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow058Cols136
  refine factorColumnsStep 128 8 ?_ factorRow058Cols128
  refine factorColumnsStep 120 8 ?_ factorRow058Cols120
  refine factorColumnsStep 112 8 ?_ factorRow058Cols112
  refine factorColumnsStep 104 8 ?_ factorRow058Cols104
  refine factorColumnsStep 96 8 ?_ factorRow058Cols096
  refine factorColumnsStep 88 8 ?_ factorRow058Cols088
  refine factorColumnsStep 80 8 ?_ factorRow058Cols080
  refine factorColumnsStep 72 8 ?_ factorRow058Cols072
  refine factorColumnsStep 64 8 ?_ factorRow058Cols064
  refine factorColumnsStep 56 8 ?_ factorRow058Cols056
  refine factorColumnsStep 48 8 ?_ factorRow058Cols048
  refine factorColumnsStep 40 8 ?_ factorRow058Cols040
  refine factorColumnsStep 32 8 ?_ factorRow058Cols032
  refine factorColumnsStep 24 8 ?_ factorRow058Cols024
  refine factorColumnsStep 16 8 ?_ factorRow058Cols016
  refine factorColumnsStep 8 8 ?_ factorRow058Cols008
  refine factorColumnsStep 0 8 ?_ factorRow058Cols000
  exact factorColumnsEmpty 58

private theorem factorRow059Cols000 : FactorBlock 59 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols008 : FactorBlock 59 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols016 : FactorBlock 59 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols024 : FactorBlock 59 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols032 : FactorBlock 59 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols040 : FactorBlock 59 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols048 : FactorBlock 59 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols056 : FactorBlock 59 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols064 : FactorBlock 59 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols072 : FactorBlock 59 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols080 : FactorBlock 59 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols088 : FactorBlock 59 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols096 : FactorBlock 59 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols104 : FactorBlock 59 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols112 : FactorBlock 59 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols120 : FactorBlock 59 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols128 : FactorBlock 59 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059Cols136 : FactorBlock 59 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow059 : FactorRow 59 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow059Cols136
  refine factorColumnsStep 128 8 ?_ factorRow059Cols128
  refine factorColumnsStep 120 8 ?_ factorRow059Cols120
  refine factorColumnsStep 112 8 ?_ factorRow059Cols112
  refine factorColumnsStep 104 8 ?_ factorRow059Cols104
  refine factorColumnsStep 96 8 ?_ factorRow059Cols096
  refine factorColumnsStep 88 8 ?_ factorRow059Cols088
  refine factorColumnsStep 80 8 ?_ factorRow059Cols080
  refine factorColumnsStep 72 8 ?_ factorRow059Cols072
  refine factorColumnsStep 64 8 ?_ factorRow059Cols064
  refine factorColumnsStep 56 8 ?_ factorRow059Cols056
  refine factorColumnsStep 48 8 ?_ factorRow059Cols048
  refine factorColumnsStep 40 8 ?_ factorRow059Cols040
  refine factorColumnsStep 32 8 ?_ factorRow059Cols032
  refine factorColumnsStep 24 8 ?_ factorRow059Cols024
  refine factorColumnsStep 16 8 ?_ factorRow059Cols016
  refine factorColumnsStep 8 8 ?_ factorRow059Cols008
  refine factorColumnsStep 0 8 ?_ factorRow059Cols000
  exact factorColumnsEmpty 59

private theorem factorRow060Cols000 : FactorBlock 60 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols008 : FactorBlock 60 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols016 : FactorBlock 60 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols024 : FactorBlock 60 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols032 : FactorBlock 60 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols040 : FactorBlock 60 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols048 : FactorBlock 60 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols056 : FactorBlock 60 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols064 : FactorBlock 60 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols072 : FactorBlock 60 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols080 : FactorBlock 60 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols088 : FactorBlock 60 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols096 : FactorBlock 60 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols104 : FactorBlock 60 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols112 : FactorBlock 60 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols120 : FactorBlock 60 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols128 : FactorBlock 60 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060Cols136 : FactorBlock 60 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow060 : FactorRow 60 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow060Cols136
  refine factorColumnsStep 128 8 ?_ factorRow060Cols128
  refine factorColumnsStep 120 8 ?_ factorRow060Cols120
  refine factorColumnsStep 112 8 ?_ factorRow060Cols112
  refine factorColumnsStep 104 8 ?_ factorRow060Cols104
  refine factorColumnsStep 96 8 ?_ factorRow060Cols096
  refine factorColumnsStep 88 8 ?_ factorRow060Cols088
  refine factorColumnsStep 80 8 ?_ factorRow060Cols080
  refine factorColumnsStep 72 8 ?_ factorRow060Cols072
  refine factorColumnsStep 64 8 ?_ factorRow060Cols064
  refine factorColumnsStep 56 8 ?_ factorRow060Cols056
  refine factorColumnsStep 48 8 ?_ factorRow060Cols048
  refine factorColumnsStep 40 8 ?_ factorRow060Cols040
  refine factorColumnsStep 32 8 ?_ factorRow060Cols032
  refine factorColumnsStep 24 8 ?_ factorRow060Cols024
  refine factorColumnsStep 16 8 ?_ factorRow060Cols016
  refine factorColumnsStep 8 8 ?_ factorRow060Cols008
  refine factorColumnsStep 0 8 ?_ factorRow060Cols000
  exact factorColumnsEmpty 60

private theorem factorRow061Cols000 : FactorBlock 61 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols008 : FactorBlock 61 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols016 : FactorBlock 61 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols024 : FactorBlock 61 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols032 : FactorBlock 61 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols040 : FactorBlock 61 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols048 : FactorBlock 61 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols056 : FactorBlock 61 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols064 : FactorBlock 61 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols072 : FactorBlock 61 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols080 : FactorBlock 61 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols088 : FactorBlock 61 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols096 : FactorBlock 61 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols104 : FactorBlock 61 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols112 : FactorBlock 61 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols120 : FactorBlock 61 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols128 : FactorBlock 61 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061Cols136 : FactorBlock 61 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow061 : FactorRow 61 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow061Cols136
  refine factorColumnsStep 128 8 ?_ factorRow061Cols128
  refine factorColumnsStep 120 8 ?_ factorRow061Cols120
  refine factorColumnsStep 112 8 ?_ factorRow061Cols112
  refine factorColumnsStep 104 8 ?_ factorRow061Cols104
  refine factorColumnsStep 96 8 ?_ factorRow061Cols096
  refine factorColumnsStep 88 8 ?_ factorRow061Cols088
  refine factorColumnsStep 80 8 ?_ factorRow061Cols080
  refine factorColumnsStep 72 8 ?_ factorRow061Cols072
  refine factorColumnsStep 64 8 ?_ factorRow061Cols064
  refine factorColumnsStep 56 8 ?_ factorRow061Cols056
  refine factorColumnsStep 48 8 ?_ factorRow061Cols048
  refine factorColumnsStep 40 8 ?_ factorRow061Cols040
  refine factorColumnsStep 32 8 ?_ factorRow061Cols032
  refine factorColumnsStep 24 8 ?_ factorRow061Cols024
  refine factorColumnsStep 16 8 ?_ factorRow061Cols016
  refine factorColumnsStep 8 8 ?_ factorRow061Cols008
  refine factorColumnsStep 0 8 ?_ factorRow061Cols000
  exact factorColumnsEmpty 61

private theorem factorRow062Cols000 : FactorBlock 62 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols008 : FactorBlock 62 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols016 : FactorBlock 62 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols024 : FactorBlock 62 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols032 : FactorBlock 62 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols040 : FactorBlock 62 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols048 : FactorBlock 62 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols056 : FactorBlock 62 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols064 : FactorBlock 62 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols072 : FactorBlock 62 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols080 : FactorBlock 62 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols088 : FactorBlock 62 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols096 : FactorBlock 62 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols104 : FactorBlock 62 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols112 : FactorBlock 62 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols120 : FactorBlock 62 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols128 : FactorBlock 62 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062Cols136 : FactorBlock 62 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow062 : FactorRow 62 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow062Cols136
  refine factorColumnsStep 128 8 ?_ factorRow062Cols128
  refine factorColumnsStep 120 8 ?_ factorRow062Cols120
  refine factorColumnsStep 112 8 ?_ factorRow062Cols112
  refine factorColumnsStep 104 8 ?_ factorRow062Cols104
  refine factorColumnsStep 96 8 ?_ factorRow062Cols096
  refine factorColumnsStep 88 8 ?_ factorRow062Cols088
  refine factorColumnsStep 80 8 ?_ factorRow062Cols080
  refine factorColumnsStep 72 8 ?_ factorRow062Cols072
  refine factorColumnsStep 64 8 ?_ factorRow062Cols064
  refine factorColumnsStep 56 8 ?_ factorRow062Cols056
  refine factorColumnsStep 48 8 ?_ factorRow062Cols048
  refine factorColumnsStep 40 8 ?_ factorRow062Cols040
  refine factorColumnsStep 32 8 ?_ factorRow062Cols032
  refine factorColumnsStep 24 8 ?_ factorRow062Cols024
  refine factorColumnsStep 16 8 ?_ factorRow062Cols016
  refine factorColumnsStep 8 8 ?_ factorRow062Cols008
  refine factorColumnsStep 0 8 ?_ factorRow062Cols000
  exact factorColumnsEmpty 62

private theorem factorRow063Cols000 : FactorBlock 63 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols008 : FactorBlock 63 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols016 : FactorBlock 63 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols024 : FactorBlock 63 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols032 : FactorBlock 63 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols040 : FactorBlock 63 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols048 : FactorBlock 63 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols056 : FactorBlock 63 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols064 : FactorBlock 63 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols072 : FactorBlock 63 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols080 : FactorBlock 63 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols088 : FactorBlock 63 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols096 : FactorBlock 63 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols104 : FactorBlock 63 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols112 : FactorBlock 63 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols120 : FactorBlock 63 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols128 : FactorBlock 63 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063Cols136 : FactorBlock 63 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow063 : FactorRow 63 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow063Cols136
  refine factorColumnsStep 128 8 ?_ factorRow063Cols128
  refine factorColumnsStep 120 8 ?_ factorRow063Cols120
  refine factorColumnsStep 112 8 ?_ factorRow063Cols112
  refine factorColumnsStep 104 8 ?_ factorRow063Cols104
  refine factorColumnsStep 96 8 ?_ factorRow063Cols096
  refine factorColumnsStep 88 8 ?_ factorRow063Cols088
  refine factorColumnsStep 80 8 ?_ factorRow063Cols080
  refine factorColumnsStep 72 8 ?_ factorRow063Cols072
  refine factorColumnsStep 64 8 ?_ factorRow063Cols064
  refine factorColumnsStep 56 8 ?_ factorRow063Cols056
  refine factorColumnsStep 48 8 ?_ factorRow063Cols048
  refine factorColumnsStep 40 8 ?_ factorRow063Cols040
  refine factorColumnsStep 32 8 ?_ factorRow063Cols032
  refine factorColumnsStep 24 8 ?_ factorRow063Cols024
  refine factorColumnsStep 16 8 ?_ factorRow063Cols016
  refine factorColumnsStep 8 8 ?_ factorRow063Cols008
  refine factorColumnsStep 0 8 ?_ factorRow063Cols000
  exact factorColumnsEmpty 63

private theorem factorRow064Cols000 : FactorBlock 64 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols008 : FactorBlock 64 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols016 : FactorBlock 64 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols024 : FactorBlock 64 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols032 : FactorBlock 64 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols040 : FactorBlock 64 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols048 : FactorBlock 64 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols056 : FactorBlock 64 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols064 : FactorBlock 64 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols072 : FactorBlock 64 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols080 : FactorBlock 64 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols088 : FactorBlock 64 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols096 : FactorBlock 64 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols104 : FactorBlock 64 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols112 : FactorBlock 64 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols120 : FactorBlock 64 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols128 : FactorBlock 64 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064Cols136 : FactorBlock 64 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow064 : FactorRow 64 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow064Cols136
  refine factorColumnsStep 128 8 ?_ factorRow064Cols128
  refine factorColumnsStep 120 8 ?_ factorRow064Cols120
  refine factorColumnsStep 112 8 ?_ factorRow064Cols112
  refine factorColumnsStep 104 8 ?_ factorRow064Cols104
  refine factorColumnsStep 96 8 ?_ factorRow064Cols096
  refine factorColumnsStep 88 8 ?_ factorRow064Cols088
  refine factorColumnsStep 80 8 ?_ factorRow064Cols080
  refine factorColumnsStep 72 8 ?_ factorRow064Cols072
  refine factorColumnsStep 64 8 ?_ factorRow064Cols064
  refine factorColumnsStep 56 8 ?_ factorRow064Cols056
  refine factorColumnsStep 48 8 ?_ factorRow064Cols048
  refine factorColumnsStep 40 8 ?_ factorRow064Cols040
  refine factorColumnsStep 32 8 ?_ factorRow064Cols032
  refine factorColumnsStep 24 8 ?_ factorRow064Cols024
  refine factorColumnsStep 16 8 ?_ factorRow064Cols016
  refine factorColumnsStep 8 8 ?_ factorRow064Cols008
  refine factorColumnsStep 0 8 ?_ factorRow064Cols000
  exact factorColumnsEmpty 64

private theorem factorRow065Cols000 : FactorBlock 65 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols008 : FactorBlock 65 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols016 : FactorBlock 65 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols024 : FactorBlock 65 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols032 : FactorBlock 65 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols040 : FactorBlock 65 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols048 : FactorBlock 65 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols056 : FactorBlock 65 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols064 : FactorBlock 65 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols072 : FactorBlock 65 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols080 : FactorBlock 65 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols088 : FactorBlock 65 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols096 : FactorBlock 65 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols104 : FactorBlock 65 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols112 : FactorBlock 65 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols120 : FactorBlock 65 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols128 : FactorBlock 65 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065Cols136 : FactorBlock 65 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow065 : FactorRow 65 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow065Cols136
  refine factorColumnsStep 128 8 ?_ factorRow065Cols128
  refine factorColumnsStep 120 8 ?_ factorRow065Cols120
  refine factorColumnsStep 112 8 ?_ factorRow065Cols112
  refine factorColumnsStep 104 8 ?_ factorRow065Cols104
  refine factorColumnsStep 96 8 ?_ factorRow065Cols096
  refine factorColumnsStep 88 8 ?_ factorRow065Cols088
  refine factorColumnsStep 80 8 ?_ factorRow065Cols080
  refine factorColumnsStep 72 8 ?_ factorRow065Cols072
  refine factorColumnsStep 64 8 ?_ factorRow065Cols064
  refine factorColumnsStep 56 8 ?_ factorRow065Cols056
  refine factorColumnsStep 48 8 ?_ factorRow065Cols048
  refine factorColumnsStep 40 8 ?_ factorRow065Cols040
  refine factorColumnsStep 32 8 ?_ factorRow065Cols032
  refine factorColumnsStep 24 8 ?_ factorRow065Cols024
  refine factorColumnsStep 16 8 ?_ factorRow065Cols016
  refine factorColumnsStep 8 8 ?_ factorRow065Cols008
  refine factorColumnsStep 0 8 ?_ factorRow065Cols000
  exact factorColumnsEmpty 65

private theorem factorRow066Cols000 : FactorBlock 66 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols008 : FactorBlock 66 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols016 : FactorBlock 66 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols024 : FactorBlock 66 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols032 : FactorBlock 66 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols040 : FactorBlock 66 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols048 : FactorBlock 66 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols056 : FactorBlock 66 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols064 : FactorBlock 66 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols072 : FactorBlock 66 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols080 : FactorBlock 66 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols088 : FactorBlock 66 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols096 : FactorBlock 66 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols104 : FactorBlock 66 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols112 : FactorBlock 66 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols120 : FactorBlock 66 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols128 : FactorBlock 66 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066Cols136 : FactorBlock 66 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow066 : FactorRow 66 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow066Cols136
  refine factorColumnsStep 128 8 ?_ factorRow066Cols128
  refine factorColumnsStep 120 8 ?_ factorRow066Cols120
  refine factorColumnsStep 112 8 ?_ factorRow066Cols112
  refine factorColumnsStep 104 8 ?_ factorRow066Cols104
  refine factorColumnsStep 96 8 ?_ factorRow066Cols096
  refine factorColumnsStep 88 8 ?_ factorRow066Cols088
  refine factorColumnsStep 80 8 ?_ factorRow066Cols080
  refine factorColumnsStep 72 8 ?_ factorRow066Cols072
  refine factorColumnsStep 64 8 ?_ factorRow066Cols064
  refine factorColumnsStep 56 8 ?_ factorRow066Cols056
  refine factorColumnsStep 48 8 ?_ factorRow066Cols048
  refine factorColumnsStep 40 8 ?_ factorRow066Cols040
  refine factorColumnsStep 32 8 ?_ factorRow066Cols032
  refine factorColumnsStep 24 8 ?_ factorRow066Cols024
  refine factorColumnsStep 16 8 ?_ factorRow066Cols016
  refine factorColumnsStep 8 8 ?_ factorRow066Cols008
  refine factorColumnsStep 0 8 ?_ factorRow066Cols000
  exact factorColumnsEmpty 66

private theorem factorRow067Cols000 : FactorBlock 67 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols008 : FactorBlock 67 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols016 : FactorBlock 67 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols024 : FactorBlock 67 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols032 : FactorBlock 67 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols040 : FactorBlock 67 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols048 : FactorBlock 67 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols056 : FactorBlock 67 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols064 : FactorBlock 67 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols072 : FactorBlock 67 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols080 : FactorBlock 67 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols088 : FactorBlock 67 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols096 : FactorBlock 67 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols104 : FactorBlock 67 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols112 : FactorBlock 67 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols120 : FactorBlock 67 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols128 : FactorBlock 67 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067Cols136 : FactorBlock 67 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow067 : FactorRow 67 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow067Cols136
  refine factorColumnsStep 128 8 ?_ factorRow067Cols128
  refine factorColumnsStep 120 8 ?_ factorRow067Cols120
  refine factorColumnsStep 112 8 ?_ factorRow067Cols112
  refine factorColumnsStep 104 8 ?_ factorRow067Cols104
  refine factorColumnsStep 96 8 ?_ factorRow067Cols096
  refine factorColumnsStep 88 8 ?_ factorRow067Cols088
  refine factorColumnsStep 80 8 ?_ factorRow067Cols080
  refine factorColumnsStep 72 8 ?_ factorRow067Cols072
  refine factorColumnsStep 64 8 ?_ factorRow067Cols064
  refine factorColumnsStep 56 8 ?_ factorRow067Cols056
  refine factorColumnsStep 48 8 ?_ factorRow067Cols048
  refine factorColumnsStep 40 8 ?_ factorRow067Cols040
  refine factorColumnsStep 32 8 ?_ factorRow067Cols032
  refine factorColumnsStep 24 8 ?_ factorRow067Cols024
  refine factorColumnsStep 16 8 ?_ factorRow067Cols016
  refine factorColumnsStep 8 8 ?_ factorRow067Cols008
  refine factorColumnsStep 0 8 ?_ factorRow067Cols000
  exact factorColumnsEmpty 67

private theorem factorRow068Cols000 : FactorBlock 68 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols008 : FactorBlock 68 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols016 : FactorBlock 68 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols024 : FactorBlock 68 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols032 : FactorBlock 68 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols040 : FactorBlock 68 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols048 : FactorBlock 68 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols056 : FactorBlock 68 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols064 : FactorBlock 68 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols072 : FactorBlock 68 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols080 : FactorBlock 68 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols088 : FactorBlock 68 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols096 : FactorBlock 68 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols104 : FactorBlock 68 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols112 : FactorBlock 68 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols120 : FactorBlock 68 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols128 : FactorBlock 68 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068Cols136 : FactorBlock 68 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow068 : FactorRow 68 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow068Cols136
  refine factorColumnsStep 128 8 ?_ factorRow068Cols128
  refine factorColumnsStep 120 8 ?_ factorRow068Cols120
  refine factorColumnsStep 112 8 ?_ factorRow068Cols112
  refine factorColumnsStep 104 8 ?_ factorRow068Cols104
  refine factorColumnsStep 96 8 ?_ factorRow068Cols096
  refine factorColumnsStep 88 8 ?_ factorRow068Cols088
  refine factorColumnsStep 80 8 ?_ factorRow068Cols080
  refine factorColumnsStep 72 8 ?_ factorRow068Cols072
  refine factorColumnsStep 64 8 ?_ factorRow068Cols064
  refine factorColumnsStep 56 8 ?_ factorRow068Cols056
  refine factorColumnsStep 48 8 ?_ factorRow068Cols048
  refine factorColumnsStep 40 8 ?_ factorRow068Cols040
  refine factorColumnsStep 32 8 ?_ factorRow068Cols032
  refine factorColumnsStep 24 8 ?_ factorRow068Cols024
  refine factorColumnsStep 16 8 ?_ factorRow068Cols016
  refine factorColumnsStep 8 8 ?_ factorRow068Cols008
  refine factorColumnsStep 0 8 ?_ factorRow068Cols000
  exact factorColumnsEmpty 68

private theorem factorRow069Cols000 : FactorBlock 69 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols008 : FactorBlock 69 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols016 : FactorBlock 69 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols024 : FactorBlock 69 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols032 : FactorBlock 69 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols040 : FactorBlock 69 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols048 : FactorBlock 69 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols056 : FactorBlock 69 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols064 : FactorBlock 69 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols072 : FactorBlock 69 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols080 : FactorBlock 69 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols088 : FactorBlock 69 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols096 : FactorBlock 69 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols104 : FactorBlock 69 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols112 : FactorBlock 69 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols120 : FactorBlock 69 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols128 : FactorBlock 69 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069Cols136 : FactorBlock 69 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow069 : FactorRow 69 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow069Cols136
  refine factorColumnsStep 128 8 ?_ factorRow069Cols128
  refine factorColumnsStep 120 8 ?_ factorRow069Cols120
  refine factorColumnsStep 112 8 ?_ factorRow069Cols112
  refine factorColumnsStep 104 8 ?_ factorRow069Cols104
  refine factorColumnsStep 96 8 ?_ factorRow069Cols096
  refine factorColumnsStep 88 8 ?_ factorRow069Cols088
  refine factorColumnsStep 80 8 ?_ factorRow069Cols080
  refine factorColumnsStep 72 8 ?_ factorRow069Cols072
  refine factorColumnsStep 64 8 ?_ factorRow069Cols064
  refine factorColumnsStep 56 8 ?_ factorRow069Cols056
  refine factorColumnsStep 48 8 ?_ factorRow069Cols048
  refine factorColumnsStep 40 8 ?_ factorRow069Cols040
  refine factorColumnsStep 32 8 ?_ factorRow069Cols032
  refine factorColumnsStep 24 8 ?_ factorRow069Cols024
  refine factorColumnsStep 16 8 ?_ factorRow069Cols016
  refine factorColumnsStep 8 8 ?_ factorRow069Cols008
  refine factorColumnsStep 0 8 ?_ factorRow069Cols000
  exact factorColumnsEmpty 69

private theorem factorRow070Cols000 : FactorBlock 70 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols008 : FactorBlock 70 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols016 : FactorBlock 70 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols024 : FactorBlock 70 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols032 : FactorBlock 70 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols040 : FactorBlock 70 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols048 : FactorBlock 70 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols056 : FactorBlock 70 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols064 : FactorBlock 70 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols072 : FactorBlock 70 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols080 : FactorBlock 70 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols088 : FactorBlock 70 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols096 : FactorBlock 70 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols104 : FactorBlock 70 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols112 : FactorBlock 70 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols120 : FactorBlock 70 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols128 : FactorBlock 70 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070Cols136 : FactorBlock 70 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow070 : FactorRow 70 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow070Cols136
  refine factorColumnsStep 128 8 ?_ factorRow070Cols128
  refine factorColumnsStep 120 8 ?_ factorRow070Cols120
  refine factorColumnsStep 112 8 ?_ factorRow070Cols112
  refine factorColumnsStep 104 8 ?_ factorRow070Cols104
  refine factorColumnsStep 96 8 ?_ factorRow070Cols096
  refine factorColumnsStep 88 8 ?_ factorRow070Cols088
  refine factorColumnsStep 80 8 ?_ factorRow070Cols080
  refine factorColumnsStep 72 8 ?_ factorRow070Cols072
  refine factorColumnsStep 64 8 ?_ factorRow070Cols064
  refine factorColumnsStep 56 8 ?_ factorRow070Cols056
  refine factorColumnsStep 48 8 ?_ factorRow070Cols048
  refine factorColumnsStep 40 8 ?_ factorRow070Cols040
  refine factorColumnsStep 32 8 ?_ factorRow070Cols032
  refine factorColumnsStep 24 8 ?_ factorRow070Cols024
  refine factorColumnsStep 16 8 ?_ factorRow070Cols016
  refine factorColumnsStep 8 8 ?_ factorRow070Cols008
  refine factorColumnsStep 0 8 ?_ factorRow070Cols000
  exact factorColumnsEmpty 70

private theorem factorRow071Cols000 : FactorBlock 71 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols008 : FactorBlock 71 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols016 : FactorBlock 71 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols024 : FactorBlock 71 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols032 : FactorBlock 71 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols040 : FactorBlock 71 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols048 : FactorBlock 71 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols056 : FactorBlock 71 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols064 : FactorBlock 71 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols072 : FactorBlock 71 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols080 : FactorBlock 71 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols088 : FactorBlock 71 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols096 : FactorBlock 71 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols104 : FactorBlock 71 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols112 : FactorBlock 71 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols120 : FactorBlock 71 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols128 : FactorBlock 71 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071Cols136 : FactorBlock 71 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow071 : FactorRow 71 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow071Cols136
  refine factorColumnsStep 128 8 ?_ factorRow071Cols128
  refine factorColumnsStep 120 8 ?_ factorRow071Cols120
  refine factorColumnsStep 112 8 ?_ factorRow071Cols112
  refine factorColumnsStep 104 8 ?_ factorRow071Cols104
  refine factorColumnsStep 96 8 ?_ factorRow071Cols096
  refine factorColumnsStep 88 8 ?_ factorRow071Cols088
  refine factorColumnsStep 80 8 ?_ factorRow071Cols080
  refine factorColumnsStep 72 8 ?_ factorRow071Cols072
  refine factorColumnsStep 64 8 ?_ factorRow071Cols064
  refine factorColumnsStep 56 8 ?_ factorRow071Cols056
  refine factorColumnsStep 48 8 ?_ factorRow071Cols048
  refine factorColumnsStep 40 8 ?_ factorRow071Cols040
  refine factorColumnsStep 32 8 ?_ factorRow071Cols032
  refine factorColumnsStep 24 8 ?_ factorRow071Cols024
  refine factorColumnsStep 16 8 ?_ factorRow071Cols016
  refine factorColumnsStep 8 8 ?_ factorRow071Cols008
  refine factorColumnsStep 0 8 ?_ factorRow071Cols000
  exact factorColumnsEmpty 71

private theorem factorRow072Cols000 : FactorBlock 72 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols008 : FactorBlock 72 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols016 : FactorBlock 72 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols024 : FactorBlock 72 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols032 : FactorBlock 72 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols040 : FactorBlock 72 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols048 : FactorBlock 72 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols056 : FactorBlock 72 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols064 : FactorBlock 72 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols072 : FactorBlock 72 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols080 : FactorBlock 72 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols088 : FactorBlock 72 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols096 : FactorBlock 72 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols104 : FactorBlock 72 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols112 : FactorBlock 72 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols120 : FactorBlock 72 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols128 : FactorBlock 72 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072Cols136 : FactorBlock 72 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow072 : FactorRow 72 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow072Cols136
  refine factorColumnsStep 128 8 ?_ factorRow072Cols128
  refine factorColumnsStep 120 8 ?_ factorRow072Cols120
  refine factorColumnsStep 112 8 ?_ factorRow072Cols112
  refine factorColumnsStep 104 8 ?_ factorRow072Cols104
  refine factorColumnsStep 96 8 ?_ factorRow072Cols096
  refine factorColumnsStep 88 8 ?_ factorRow072Cols088
  refine factorColumnsStep 80 8 ?_ factorRow072Cols080
  refine factorColumnsStep 72 8 ?_ factorRow072Cols072
  refine factorColumnsStep 64 8 ?_ factorRow072Cols064
  refine factorColumnsStep 56 8 ?_ factorRow072Cols056
  refine factorColumnsStep 48 8 ?_ factorRow072Cols048
  refine factorColumnsStep 40 8 ?_ factorRow072Cols040
  refine factorColumnsStep 32 8 ?_ factorRow072Cols032
  refine factorColumnsStep 24 8 ?_ factorRow072Cols024
  refine factorColumnsStep 16 8 ?_ factorRow072Cols016
  refine factorColumnsStep 8 8 ?_ factorRow072Cols008
  refine factorColumnsStep 0 8 ?_ factorRow072Cols000
  exact factorColumnsEmpty 72

private theorem factorRow073Cols000 : FactorBlock 73 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols008 : FactorBlock 73 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols016 : FactorBlock 73 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols024 : FactorBlock 73 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols032 : FactorBlock 73 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols040 : FactorBlock 73 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols048 : FactorBlock 73 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols056 : FactorBlock 73 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols064 : FactorBlock 73 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols072 : FactorBlock 73 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols080 : FactorBlock 73 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols088 : FactorBlock 73 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols096 : FactorBlock 73 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols104 : FactorBlock 73 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols112 : FactorBlock 73 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols120 : FactorBlock 73 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols128 : FactorBlock 73 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073Cols136 : FactorBlock 73 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow073 : FactorRow 73 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow073Cols136
  refine factorColumnsStep 128 8 ?_ factorRow073Cols128
  refine factorColumnsStep 120 8 ?_ factorRow073Cols120
  refine factorColumnsStep 112 8 ?_ factorRow073Cols112
  refine factorColumnsStep 104 8 ?_ factorRow073Cols104
  refine factorColumnsStep 96 8 ?_ factorRow073Cols096
  refine factorColumnsStep 88 8 ?_ factorRow073Cols088
  refine factorColumnsStep 80 8 ?_ factorRow073Cols080
  refine factorColumnsStep 72 8 ?_ factorRow073Cols072
  refine factorColumnsStep 64 8 ?_ factorRow073Cols064
  refine factorColumnsStep 56 8 ?_ factorRow073Cols056
  refine factorColumnsStep 48 8 ?_ factorRow073Cols048
  refine factorColumnsStep 40 8 ?_ factorRow073Cols040
  refine factorColumnsStep 32 8 ?_ factorRow073Cols032
  refine factorColumnsStep 24 8 ?_ factorRow073Cols024
  refine factorColumnsStep 16 8 ?_ factorRow073Cols016
  refine factorColumnsStep 8 8 ?_ factorRow073Cols008
  refine factorColumnsStep 0 8 ?_ factorRow073Cols000
  exact factorColumnsEmpty 73

private theorem factorRow074Cols000 : FactorBlock 74 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols008 : FactorBlock 74 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols016 : FactorBlock 74 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols024 : FactorBlock 74 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols032 : FactorBlock 74 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols040 : FactorBlock 74 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols048 : FactorBlock 74 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols056 : FactorBlock 74 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols064 : FactorBlock 74 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols072 : FactorBlock 74 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols080 : FactorBlock 74 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols088 : FactorBlock 74 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols096 : FactorBlock 74 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols104 : FactorBlock 74 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols112 : FactorBlock 74 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols120 : FactorBlock 74 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols128 : FactorBlock 74 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074Cols136 : FactorBlock 74 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow074 : FactorRow 74 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow074Cols136
  refine factorColumnsStep 128 8 ?_ factorRow074Cols128
  refine factorColumnsStep 120 8 ?_ factorRow074Cols120
  refine factorColumnsStep 112 8 ?_ factorRow074Cols112
  refine factorColumnsStep 104 8 ?_ factorRow074Cols104
  refine factorColumnsStep 96 8 ?_ factorRow074Cols096
  refine factorColumnsStep 88 8 ?_ factorRow074Cols088
  refine factorColumnsStep 80 8 ?_ factorRow074Cols080
  refine factorColumnsStep 72 8 ?_ factorRow074Cols072
  refine factorColumnsStep 64 8 ?_ factorRow074Cols064
  refine factorColumnsStep 56 8 ?_ factorRow074Cols056
  refine factorColumnsStep 48 8 ?_ factorRow074Cols048
  refine factorColumnsStep 40 8 ?_ factorRow074Cols040
  refine factorColumnsStep 32 8 ?_ factorRow074Cols032
  refine factorColumnsStep 24 8 ?_ factorRow074Cols024
  refine factorColumnsStep 16 8 ?_ factorRow074Cols016
  refine factorColumnsStep 8 8 ?_ factorRow074Cols008
  refine factorColumnsStep 0 8 ?_ factorRow074Cols000
  exact factorColumnsEmpty 74

private theorem factorRow075Cols000 : FactorBlock 75 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols008 : FactorBlock 75 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols016 : FactorBlock 75 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols024 : FactorBlock 75 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols032 : FactorBlock 75 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols040 : FactorBlock 75 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols048 : FactorBlock 75 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols056 : FactorBlock 75 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols064 : FactorBlock 75 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols072 : FactorBlock 75 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols080 : FactorBlock 75 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols088 : FactorBlock 75 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols096 : FactorBlock 75 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols104 : FactorBlock 75 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols112 : FactorBlock 75 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols120 : FactorBlock 75 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols128 : FactorBlock 75 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075Cols136 : FactorBlock 75 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow075 : FactorRow 75 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow075Cols136
  refine factorColumnsStep 128 8 ?_ factorRow075Cols128
  refine factorColumnsStep 120 8 ?_ factorRow075Cols120
  refine factorColumnsStep 112 8 ?_ factorRow075Cols112
  refine factorColumnsStep 104 8 ?_ factorRow075Cols104
  refine factorColumnsStep 96 8 ?_ factorRow075Cols096
  refine factorColumnsStep 88 8 ?_ factorRow075Cols088
  refine factorColumnsStep 80 8 ?_ factorRow075Cols080
  refine factorColumnsStep 72 8 ?_ factorRow075Cols072
  refine factorColumnsStep 64 8 ?_ factorRow075Cols064
  refine factorColumnsStep 56 8 ?_ factorRow075Cols056
  refine factorColumnsStep 48 8 ?_ factorRow075Cols048
  refine factorColumnsStep 40 8 ?_ factorRow075Cols040
  refine factorColumnsStep 32 8 ?_ factorRow075Cols032
  refine factorColumnsStep 24 8 ?_ factorRow075Cols024
  refine factorColumnsStep 16 8 ?_ factorRow075Cols016
  refine factorColumnsStep 8 8 ?_ factorRow075Cols008
  refine factorColumnsStep 0 8 ?_ factorRow075Cols000
  exact factorColumnsEmpty 75

private theorem factorRow076Cols000 : FactorBlock 76 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols008 : FactorBlock 76 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols016 : FactorBlock 76 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols024 : FactorBlock 76 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols032 : FactorBlock 76 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols040 : FactorBlock 76 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols048 : FactorBlock 76 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols056 : FactorBlock 76 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols064 : FactorBlock 76 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols072 : FactorBlock 76 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols080 : FactorBlock 76 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols088 : FactorBlock 76 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols096 : FactorBlock 76 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols104 : FactorBlock 76 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols112 : FactorBlock 76 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols120 : FactorBlock 76 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols128 : FactorBlock 76 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076Cols136 : FactorBlock 76 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow076 : FactorRow 76 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow076Cols136
  refine factorColumnsStep 128 8 ?_ factorRow076Cols128
  refine factorColumnsStep 120 8 ?_ factorRow076Cols120
  refine factorColumnsStep 112 8 ?_ factorRow076Cols112
  refine factorColumnsStep 104 8 ?_ factorRow076Cols104
  refine factorColumnsStep 96 8 ?_ factorRow076Cols096
  refine factorColumnsStep 88 8 ?_ factorRow076Cols088
  refine factorColumnsStep 80 8 ?_ factorRow076Cols080
  refine factorColumnsStep 72 8 ?_ factorRow076Cols072
  refine factorColumnsStep 64 8 ?_ factorRow076Cols064
  refine factorColumnsStep 56 8 ?_ factorRow076Cols056
  refine factorColumnsStep 48 8 ?_ factorRow076Cols048
  refine factorColumnsStep 40 8 ?_ factorRow076Cols040
  refine factorColumnsStep 32 8 ?_ factorRow076Cols032
  refine factorColumnsStep 24 8 ?_ factorRow076Cols024
  refine factorColumnsStep 16 8 ?_ factorRow076Cols016
  refine factorColumnsStep 8 8 ?_ factorRow076Cols008
  refine factorColumnsStep 0 8 ?_ factorRow076Cols000
  exact factorColumnsEmpty 76

private theorem factorRow077Cols000 : FactorBlock 77 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols008 : FactorBlock 77 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols016 : FactorBlock 77 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols024 : FactorBlock 77 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols032 : FactorBlock 77 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols040 : FactorBlock 77 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols048 : FactorBlock 77 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols056 : FactorBlock 77 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols064 : FactorBlock 77 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols072 : FactorBlock 77 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols080 : FactorBlock 77 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols088 : FactorBlock 77 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols096 : FactorBlock 77 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols104 : FactorBlock 77 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols112 : FactorBlock 77 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols120 : FactorBlock 77 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols128 : FactorBlock 77 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077Cols136 : FactorBlock 77 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow077 : FactorRow 77 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow077Cols136
  refine factorColumnsStep 128 8 ?_ factorRow077Cols128
  refine factorColumnsStep 120 8 ?_ factorRow077Cols120
  refine factorColumnsStep 112 8 ?_ factorRow077Cols112
  refine factorColumnsStep 104 8 ?_ factorRow077Cols104
  refine factorColumnsStep 96 8 ?_ factorRow077Cols096
  refine factorColumnsStep 88 8 ?_ factorRow077Cols088
  refine factorColumnsStep 80 8 ?_ factorRow077Cols080
  refine factorColumnsStep 72 8 ?_ factorRow077Cols072
  refine factorColumnsStep 64 8 ?_ factorRow077Cols064
  refine factorColumnsStep 56 8 ?_ factorRow077Cols056
  refine factorColumnsStep 48 8 ?_ factorRow077Cols048
  refine factorColumnsStep 40 8 ?_ factorRow077Cols040
  refine factorColumnsStep 32 8 ?_ factorRow077Cols032
  refine factorColumnsStep 24 8 ?_ factorRow077Cols024
  refine factorColumnsStep 16 8 ?_ factorRow077Cols016
  refine factorColumnsStep 8 8 ?_ factorRow077Cols008
  refine factorColumnsStep 0 8 ?_ factorRow077Cols000
  exact factorColumnsEmpty 77

private theorem factorRow078Cols000 : FactorBlock 78 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols008 : FactorBlock 78 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols016 : FactorBlock 78 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols024 : FactorBlock 78 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols032 : FactorBlock 78 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols040 : FactorBlock 78 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols048 : FactorBlock 78 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols056 : FactorBlock 78 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols064 : FactorBlock 78 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols072 : FactorBlock 78 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols080 : FactorBlock 78 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols088 : FactorBlock 78 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols096 : FactorBlock 78 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols104 : FactorBlock 78 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols112 : FactorBlock 78 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols120 : FactorBlock 78 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols128 : FactorBlock 78 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078Cols136 : FactorBlock 78 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow078 : FactorRow 78 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow078Cols136
  refine factorColumnsStep 128 8 ?_ factorRow078Cols128
  refine factorColumnsStep 120 8 ?_ factorRow078Cols120
  refine factorColumnsStep 112 8 ?_ factorRow078Cols112
  refine factorColumnsStep 104 8 ?_ factorRow078Cols104
  refine factorColumnsStep 96 8 ?_ factorRow078Cols096
  refine factorColumnsStep 88 8 ?_ factorRow078Cols088
  refine factorColumnsStep 80 8 ?_ factorRow078Cols080
  refine factorColumnsStep 72 8 ?_ factorRow078Cols072
  refine factorColumnsStep 64 8 ?_ factorRow078Cols064
  refine factorColumnsStep 56 8 ?_ factorRow078Cols056
  refine factorColumnsStep 48 8 ?_ factorRow078Cols048
  refine factorColumnsStep 40 8 ?_ factorRow078Cols040
  refine factorColumnsStep 32 8 ?_ factorRow078Cols032
  refine factorColumnsStep 24 8 ?_ factorRow078Cols024
  refine factorColumnsStep 16 8 ?_ factorRow078Cols016
  refine factorColumnsStep 8 8 ?_ factorRow078Cols008
  refine factorColumnsStep 0 8 ?_ factorRow078Cols000
  exact factorColumnsEmpty 78

private theorem factorRow079Cols000 : FactorBlock 79 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols008 : FactorBlock 79 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols016 : FactorBlock 79 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols024 : FactorBlock 79 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols032 : FactorBlock 79 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols040 : FactorBlock 79 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols048 : FactorBlock 79 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols056 : FactorBlock 79 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols064 : FactorBlock 79 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols072 : FactorBlock 79 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols080 : FactorBlock 79 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols088 : FactorBlock 79 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols096 : FactorBlock 79 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols104 : FactorBlock 79 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols112 : FactorBlock 79 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols120 : FactorBlock 79 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols128 : FactorBlock 79 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079Cols136 : FactorBlock 79 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow079 : FactorRow 79 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow079Cols136
  refine factorColumnsStep 128 8 ?_ factorRow079Cols128
  refine factorColumnsStep 120 8 ?_ factorRow079Cols120
  refine factorColumnsStep 112 8 ?_ factorRow079Cols112
  refine factorColumnsStep 104 8 ?_ factorRow079Cols104
  refine factorColumnsStep 96 8 ?_ factorRow079Cols096
  refine factorColumnsStep 88 8 ?_ factorRow079Cols088
  refine factorColumnsStep 80 8 ?_ factorRow079Cols080
  refine factorColumnsStep 72 8 ?_ factorRow079Cols072
  refine factorColumnsStep 64 8 ?_ factorRow079Cols064
  refine factorColumnsStep 56 8 ?_ factorRow079Cols056
  refine factorColumnsStep 48 8 ?_ factorRow079Cols048
  refine factorColumnsStep 40 8 ?_ factorRow079Cols040
  refine factorColumnsStep 32 8 ?_ factorRow079Cols032
  refine factorColumnsStep 24 8 ?_ factorRow079Cols024
  refine factorColumnsStep 16 8 ?_ factorRow079Cols016
  refine factorColumnsStep 8 8 ?_ factorRow079Cols008
  refine factorColumnsStep 0 8 ?_ factorRow079Cols000
  exact factorColumnsEmpty 79

private theorem factorRow080Cols000 : FactorBlock 80 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols008 : FactorBlock 80 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols016 : FactorBlock 80 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols024 : FactorBlock 80 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols032 : FactorBlock 80 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols040 : FactorBlock 80 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols048 : FactorBlock 80 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols056 : FactorBlock 80 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols064 : FactorBlock 80 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols072 : FactorBlock 80 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols080 : FactorBlock 80 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols088 : FactorBlock 80 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols096 : FactorBlock 80 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols104 : FactorBlock 80 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols112 : FactorBlock 80 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols120 : FactorBlock 80 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols128 : FactorBlock 80 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080Cols136 : FactorBlock 80 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow080 : FactorRow 80 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow080Cols136
  refine factorColumnsStep 128 8 ?_ factorRow080Cols128
  refine factorColumnsStep 120 8 ?_ factorRow080Cols120
  refine factorColumnsStep 112 8 ?_ factorRow080Cols112
  refine factorColumnsStep 104 8 ?_ factorRow080Cols104
  refine factorColumnsStep 96 8 ?_ factorRow080Cols096
  refine factorColumnsStep 88 8 ?_ factorRow080Cols088
  refine factorColumnsStep 80 8 ?_ factorRow080Cols080
  refine factorColumnsStep 72 8 ?_ factorRow080Cols072
  refine factorColumnsStep 64 8 ?_ factorRow080Cols064
  refine factorColumnsStep 56 8 ?_ factorRow080Cols056
  refine factorColumnsStep 48 8 ?_ factorRow080Cols048
  refine factorColumnsStep 40 8 ?_ factorRow080Cols040
  refine factorColumnsStep 32 8 ?_ factorRow080Cols032
  refine factorColumnsStep 24 8 ?_ factorRow080Cols024
  refine factorColumnsStep 16 8 ?_ factorRow080Cols016
  refine factorColumnsStep 8 8 ?_ factorRow080Cols008
  refine factorColumnsStep 0 8 ?_ factorRow080Cols000
  exact factorColumnsEmpty 80

private theorem factorRow081Cols000 : FactorBlock 81 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols008 : FactorBlock 81 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols016 : FactorBlock 81 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols024 : FactorBlock 81 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols032 : FactorBlock 81 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols040 : FactorBlock 81 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols048 : FactorBlock 81 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols056 : FactorBlock 81 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols064 : FactorBlock 81 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols072 : FactorBlock 81 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols080 : FactorBlock 81 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols088 : FactorBlock 81 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols096 : FactorBlock 81 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols104 : FactorBlock 81 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols112 : FactorBlock 81 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols120 : FactorBlock 81 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols128 : FactorBlock 81 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081Cols136 : FactorBlock 81 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow081 : FactorRow 81 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow081Cols136
  refine factorColumnsStep 128 8 ?_ factorRow081Cols128
  refine factorColumnsStep 120 8 ?_ factorRow081Cols120
  refine factorColumnsStep 112 8 ?_ factorRow081Cols112
  refine factorColumnsStep 104 8 ?_ factorRow081Cols104
  refine factorColumnsStep 96 8 ?_ factorRow081Cols096
  refine factorColumnsStep 88 8 ?_ factorRow081Cols088
  refine factorColumnsStep 80 8 ?_ factorRow081Cols080
  refine factorColumnsStep 72 8 ?_ factorRow081Cols072
  refine factorColumnsStep 64 8 ?_ factorRow081Cols064
  refine factorColumnsStep 56 8 ?_ factorRow081Cols056
  refine factorColumnsStep 48 8 ?_ factorRow081Cols048
  refine factorColumnsStep 40 8 ?_ factorRow081Cols040
  refine factorColumnsStep 32 8 ?_ factorRow081Cols032
  refine factorColumnsStep 24 8 ?_ factorRow081Cols024
  refine factorColumnsStep 16 8 ?_ factorRow081Cols016
  refine factorColumnsStep 8 8 ?_ factorRow081Cols008
  refine factorColumnsStep 0 8 ?_ factorRow081Cols000
  exact factorColumnsEmpty 81

private theorem factorRow082Cols000 : FactorBlock 82 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols008 : FactorBlock 82 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols016 : FactorBlock 82 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols024 : FactorBlock 82 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols032 : FactorBlock 82 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols040 : FactorBlock 82 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols048 : FactorBlock 82 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols056 : FactorBlock 82 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols064 : FactorBlock 82 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols072 : FactorBlock 82 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols080 : FactorBlock 82 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols088 : FactorBlock 82 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols096 : FactorBlock 82 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols104 : FactorBlock 82 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols112 : FactorBlock 82 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols120 : FactorBlock 82 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols128 : FactorBlock 82 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082Cols136 : FactorBlock 82 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow082 : FactorRow 82 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow082Cols136
  refine factorColumnsStep 128 8 ?_ factorRow082Cols128
  refine factorColumnsStep 120 8 ?_ factorRow082Cols120
  refine factorColumnsStep 112 8 ?_ factorRow082Cols112
  refine factorColumnsStep 104 8 ?_ factorRow082Cols104
  refine factorColumnsStep 96 8 ?_ factorRow082Cols096
  refine factorColumnsStep 88 8 ?_ factorRow082Cols088
  refine factorColumnsStep 80 8 ?_ factorRow082Cols080
  refine factorColumnsStep 72 8 ?_ factorRow082Cols072
  refine factorColumnsStep 64 8 ?_ factorRow082Cols064
  refine factorColumnsStep 56 8 ?_ factorRow082Cols056
  refine factorColumnsStep 48 8 ?_ factorRow082Cols048
  refine factorColumnsStep 40 8 ?_ factorRow082Cols040
  refine factorColumnsStep 32 8 ?_ factorRow082Cols032
  refine factorColumnsStep 24 8 ?_ factorRow082Cols024
  refine factorColumnsStep 16 8 ?_ factorRow082Cols016
  refine factorColumnsStep 8 8 ?_ factorRow082Cols008
  refine factorColumnsStep 0 8 ?_ factorRow082Cols000
  exact factorColumnsEmpty 82

private theorem factorRow083Cols000 : FactorBlock 83 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols008 : FactorBlock 83 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols016 : FactorBlock 83 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols024 : FactorBlock 83 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols032 : FactorBlock 83 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols040 : FactorBlock 83 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols048 : FactorBlock 83 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols056 : FactorBlock 83 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols064 : FactorBlock 83 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols072 : FactorBlock 83 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols080 : FactorBlock 83 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols088 : FactorBlock 83 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols096 : FactorBlock 83 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols104 : FactorBlock 83 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols112 : FactorBlock 83 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols120 : FactorBlock 83 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols128 : FactorBlock 83 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083Cols136 : FactorBlock 83 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow083 : FactorRow 83 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow083Cols136
  refine factorColumnsStep 128 8 ?_ factorRow083Cols128
  refine factorColumnsStep 120 8 ?_ factorRow083Cols120
  refine factorColumnsStep 112 8 ?_ factorRow083Cols112
  refine factorColumnsStep 104 8 ?_ factorRow083Cols104
  refine factorColumnsStep 96 8 ?_ factorRow083Cols096
  refine factorColumnsStep 88 8 ?_ factorRow083Cols088
  refine factorColumnsStep 80 8 ?_ factorRow083Cols080
  refine factorColumnsStep 72 8 ?_ factorRow083Cols072
  refine factorColumnsStep 64 8 ?_ factorRow083Cols064
  refine factorColumnsStep 56 8 ?_ factorRow083Cols056
  refine factorColumnsStep 48 8 ?_ factorRow083Cols048
  refine factorColumnsStep 40 8 ?_ factorRow083Cols040
  refine factorColumnsStep 32 8 ?_ factorRow083Cols032
  refine factorColumnsStep 24 8 ?_ factorRow083Cols024
  refine factorColumnsStep 16 8 ?_ factorRow083Cols016
  refine factorColumnsStep 8 8 ?_ factorRow083Cols008
  refine factorColumnsStep 0 8 ?_ factorRow083Cols000
  exact factorColumnsEmpty 83

private theorem factorRow084Cols000 : FactorBlock 84 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols008 : FactorBlock 84 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols016 : FactorBlock 84 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols024 : FactorBlock 84 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols032 : FactorBlock 84 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols040 : FactorBlock 84 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols048 : FactorBlock 84 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols056 : FactorBlock 84 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols064 : FactorBlock 84 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols072 : FactorBlock 84 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols080 : FactorBlock 84 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols088 : FactorBlock 84 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols096 : FactorBlock 84 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols104 : FactorBlock 84 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols112 : FactorBlock 84 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols120 : FactorBlock 84 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols128 : FactorBlock 84 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084Cols136 : FactorBlock 84 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow084 : FactorRow 84 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow084Cols136
  refine factorColumnsStep 128 8 ?_ factorRow084Cols128
  refine factorColumnsStep 120 8 ?_ factorRow084Cols120
  refine factorColumnsStep 112 8 ?_ factorRow084Cols112
  refine factorColumnsStep 104 8 ?_ factorRow084Cols104
  refine factorColumnsStep 96 8 ?_ factorRow084Cols096
  refine factorColumnsStep 88 8 ?_ factorRow084Cols088
  refine factorColumnsStep 80 8 ?_ factorRow084Cols080
  refine factorColumnsStep 72 8 ?_ factorRow084Cols072
  refine factorColumnsStep 64 8 ?_ factorRow084Cols064
  refine factorColumnsStep 56 8 ?_ factorRow084Cols056
  refine factorColumnsStep 48 8 ?_ factorRow084Cols048
  refine factorColumnsStep 40 8 ?_ factorRow084Cols040
  refine factorColumnsStep 32 8 ?_ factorRow084Cols032
  refine factorColumnsStep 24 8 ?_ factorRow084Cols024
  refine factorColumnsStep 16 8 ?_ factorRow084Cols016
  refine factorColumnsStep 8 8 ?_ factorRow084Cols008
  refine factorColumnsStep 0 8 ?_ factorRow084Cols000
  exact factorColumnsEmpty 84

private theorem factorRow085Cols000 : FactorBlock 85 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols008 : FactorBlock 85 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols016 : FactorBlock 85 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols024 : FactorBlock 85 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols032 : FactorBlock 85 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols040 : FactorBlock 85 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols048 : FactorBlock 85 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols056 : FactorBlock 85 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols064 : FactorBlock 85 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols072 : FactorBlock 85 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols080 : FactorBlock 85 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols088 : FactorBlock 85 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols096 : FactorBlock 85 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols104 : FactorBlock 85 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols112 : FactorBlock 85 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols120 : FactorBlock 85 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols128 : FactorBlock 85 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085Cols136 : FactorBlock 85 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow085 : FactorRow 85 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow085Cols136
  refine factorColumnsStep 128 8 ?_ factorRow085Cols128
  refine factorColumnsStep 120 8 ?_ factorRow085Cols120
  refine factorColumnsStep 112 8 ?_ factorRow085Cols112
  refine factorColumnsStep 104 8 ?_ factorRow085Cols104
  refine factorColumnsStep 96 8 ?_ factorRow085Cols096
  refine factorColumnsStep 88 8 ?_ factorRow085Cols088
  refine factorColumnsStep 80 8 ?_ factorRow085Cols080
  refine factorColumnsStep 72 8 ?_ factorRow085Cols072
  refine factorColumnsStep 64 8 ?_ factorRow085Cols064
  refine factorColumnsStep 56 8 ?_ factorRow085Cols056
  refine factorColumnsStep 48 8 ?_ factorRow085Cols048
  refine factorColumnsStep 40 8 ?_ factorRow085Cols040
  refine factorColumnsStep 32 8 ?_ factorRow085Cols032
  refine factorColumnsStep 24 8 ?_ factorRow085Cols024
  refine factorColumnsStep 16 8 ?_ factorRow085Cols016
  refine factorColumnsStep 8 8 ?_ factorRow085Cols008
  refine factorColumnsStep 0 8 ?_ factorRow085Cols000
  exact factorColumnsEmpty 85

private theorem factorRow086Cols000 : FactorBlock 86 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols008 : FactorBlock 86 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols016 : FactorBlock 86 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols024 : FactorBlock 86 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols032 : FactorBlock 86 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols040 : FactorBlock 86 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols048 : FactorBlock 86 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols056 : FactorBlock 86 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols064 : FactorBlock 86 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols072 : FactorBlock 86 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols080 : FactorBlock 86 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols088 : FactorBlock 86 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols096 : FactorBlock 86 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols104 : FactorBlock 86 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols112 : FactorBlock 86 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols120 : FactorBlock 86 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols128 : FactorBlock 86 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086Cols136 : FactorBlock 86 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow086 : FactorRow 86 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow086Cols136
  refine factorColumnsStep 128 8 ?_ factorRow086Cols128
  refine factorColumnsStep 120 8 ?_ factorRow086Cols120
  refine factorColumnsStep 112 8 ?_ factorRow086Cols112
  refine factorColumnsStep 104 8 ?_ factorRow086Cols104
  refine factorColumnsStep 96 8 ?_ factorRow086Cols096
  refine factorColumnsStep 88 8 ?_ factorRow086Cols088
  refine factorColumnsStep 80 8 ?_ factorRow086Cols080
  refine factorColumnsStep 72 8 ?_ factorRow086Cols072
  refine factorColumnsStep 64 8 ?_ factorRow086Cols064
  refine factorColumnsStep 56 8 ?_ factorRow086Cols056
  refine factorColumnsStep 48 8 ?_ factorRow086Cols048
  refine factorColumnsStep 40 8 ?_ factorRow086Cols040
  refine factorColumnsStep 32 8 ?_ factorRow086Cols032
  refine factorColumnsStep 24 8 ?_ factorRow086Cols024
  refine factorColumnsStep 16 8 ?_ factorRow086Cols016
  refine factorColumnsStep 8 8 ?_ factorRow086Cols008
  refine factorColumnsStep 0 8 ?_ factorRow086Cols000
  exact factorColumnsEmpty 86

private theorem factorRow087Cols000 : FactorBlock 87 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols008 : FactorBlock 87 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols016 : FactorBlock 87 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols024 : FactorBlock 87 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols032 : FactorBlock 87 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols040 : FactorBlock 87 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols048 : FactorBlock 87 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols056 : FactorBlock 87 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols064 : FactorBlock 87 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols072 : FactorBlock 87 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols080 : FactorBlock 87 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols088 : FactorBlock 87 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols096 : FactorBlock 87 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols104 : FactorBlock 87 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols112 : FactorBlock 87 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols120 : FactorBlock 87 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols128 : FactorBlock 87 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087Cols136 : FactorBlock 87 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow087 : FactorRow 87 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow087Cols136
  refine factorColumnsStep 128 8 ?_ factorRow087Cols128
  refine factorColumnsStep 120 8 ?_ factorRow087Cols120
  refine factorColumnsStep 112 8 ?_ factorRow087Cols112
  refine factorColumnsStep 104 8 ?_ factorRow087Cols104
  refine factorColumnsStep 96 8 ?_ factorRow087Cols096
  refine factorColumnsStep 88 8 ?_ factorRow087Cols088
  refine factorColumnsStep 80 8 ?_ factorRow087Cols080
  refine factorColumnsStep 72 8 ?_ factorRow087Cols072
  refine factorColumnsStep 64 8 ?_ factorRow087Cols064
  refine factorColumnsStep 56 8 ?_ factorRow087Cols056
  refine factorColumnsStep 48 8 ?_ factorRow087Cols048
  refine factorColumnsStep 40 8 ?_ factorRow087Cols040
  refine factorColumnsStep 32 8 ?_ factorRow087Cols032
  refine factorColumnsStep 24 8 ?_ factorRow087Cols024
  refine factorColumnsStep 16 8 ?_ factorRow087Cols016
  refine factorColumnsStep 8 8 ?_ factorRow087Cols008
  refine factorColumnsStep 0 8 ?_ factorRow087Cols000
  exact factorColumnsEmpty 87

private theorem factorRow088Cols000 : FactorBlock 88 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols008 : FactorBlock 88 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols016 : FactorBlock 88 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols024 : FactorBlock 88 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols032 : FactorBlock 88 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols040 : FactorBlock 88 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols048 : FactorBlock 88 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols056 : FactorBlock 88 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols064 : FactorBlock 88 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols072 : FactorBlock 88 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols080 : FactorBlock 88 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols088 : FactorBlock 88 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols096 : FactorBlock 88 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols104 : FactorBlock 88 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols112 : FactorBlock 88 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols120 : FactorBlock 88 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols128 : FactorBlock 88 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088Cols136 : FactorBlock 88 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow088 : FactorRow 88 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow088Cols136
  refine factorColumnsStep 128 8 ?_ factorRow088Cols128
  refine factorColumnsStep 120 8 ?_ factorRow088Cols120
  refine factorColumnsStep 112 8 ?_ factorRow088Cols112
  refine factorColumnsStep 104 8 ?_ factorRow088Cols104
  refine factorColumnsStep 96 8 ?_ factorRow088Cols096
  refine factorColumnsStep 88 8 ?_ factorRow088Cols088
  refine factorColumnsStep 80 8 ?_ factorRow088Cols080
  refine factorColumnsStep 72 8 ?_ factorRow088Cols072
  refine factorColumnsStep 64 8 ?_ factorRow088Cols064
  refine factorColumnsStep 56 8 ?_ factorRow088Cols056
  refine factorColumnsStep 48 8 ?_ factorRow088Cols048
  refine factorColumnsStep 40 8 ?_ factorRow088Cols040
  refine factorColumnsStep 32 8 ?_ factorRow088Cols032
  refine factorColumnsStep 24 8 ?_ factorRow088Cols024
  refine factorColumnsStep 16 8 ?_ factorRow088Cols016
  refine factorColumnsStep 8 8 ?_ factorRow088Cols008
  refine factorColumnsStep 0 8 ?_ factorRow088Cols000
  exact factorColumnsEmpty 88

private theorem factorRow089Cols000 : FactorBlock 89 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols008 : FactorBlock 89 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols016 : FactorBlock 89 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols024 : FactorBlock 89 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols032 : FactorBlock 89 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols040 : FactorBlock 89 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols048 : FactorBlock 89 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols056 : FactorBlock 89 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols064 : FactorBlock 89 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols072 : FactorBlock 89 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols080 : FactorBlock 89 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols088 : FactorBlock 89 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols096 : FactorBlock 89 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols104 : FactorBlock 89 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols112 : FactorBlock 89 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols120 : FactorBlock 89 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols128 : FactorBlock 89 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089Cols136 : FactorBlock 89 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow089 : FactorRow 89 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow089Cols136
  refine factorColumnsStep 128 8 ?_ factorRow089Cols128
  refine factorColumnsStep 120 8 ?_ factorRow089Cols120
  refine factorColumnsStep 112 8 ?_ factorRow089Cols112
  refine factorColumnsStep 104 8 ?_ factorRow089Cols104
  refine factorColumnsStep 96 8 ?_ factorRow089Cols096
  refine factorColumnsStep 88 8 ?_ factorRow089Cols088
  refine factorColumnsStep 80 8 ?_ factorRow089Cols080
  refine factorColumnsStep 72 8 ?_ factorRow089Cols072
  refine factorColumnsStep 64 8 ?_ factorRow089Cols064
  refine factorColumnsStep 56 8 ?_ factorRow089Cols056
  refine factorColumnsStep 48 8 ?_ factorRow089Cols048
  refine factorColumnsStep 40 8 ?_ factorRow089Cols040
  refine factorColumnsStep 32 8 ?_ factorRow089Cols032
  refine factorColumnsStep 24 8 ?_ factorRow089Cols024
  refine factorColumnsStep 16 8 ?_ factorRow089Cols016
  refine factorColumnsStep 8 8 ?_ factorRow089Cols008
  refine factorColumnsStep 0 8 ?_ factorRow089Cols000
  exact factorColumnsEmpty 89

private theorem factorRow090Cols000 : FactorBlock 90 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols008 : FactorBlock 90 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols016 : FactorBlock 90 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols024 : FactorBlock 90 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols032 : FactorBlock 90 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols040 : FactorBlock 90 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols048 : FactorBlock 90 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols056 : FactorBlock 90 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols064 : FactorBlock 90 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols072 : FactorBlock 90 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols080 : FactorBlock 90 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols088 : FactorBlock 90 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols096 : FactorBlock 90 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols104 : FactorBlock 90 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols112 : FactorBlock 90 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols120 : FactorBlock 90 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols128 : FactorBlock 90 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090Cols136 : FactorBlock 90 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow090 : FactorRow 90 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow090Cols136
  refine factorColumnsStep 128 8 ?_ factorRow090Cols128
  refine factorColumnsStep 120 8 ?_ factorRow090Cols120
  refine factorColumnsStep 112 8 ?_ factorRow090Cols112
  refine factorColumnsStep 104 8 ?_ factorRow090Cols104
  refine factorColumnsStep 96 8 ?_ factorRow090Cols096
  refine factorColumnsStep 88 8 ?_ factorRow090Cols088
  refine factorColumnsStep 80 8 ?_ factorRow090Cols080
  refine factorColumnsStep 72 8 ?_ factorRow090Cols072
  refine factorColumnsStep 64 8 ?_ factorRow090Cols064
  refine factorColumnsStep 56 8 ?_ factorRow090Cols056
  refine factorColumnsStep 48 8 ?_ factorRow090Cols048
  refine factorColumnsStep 40 8 ?_ factorRow090Cols040
  refine factorColumnsStep 32 8 ?_ factorRow090Cols032
  refine factorColumnsStep 24 8 ?_ factorRow090Cols024
  refine factorColumnsStep 16 8 ?_ factorRow090Cols016
  refine factorColumnsStep 8 8 ?_ factorRow090Cols008
  refine factorColumnsStep 0 8 ?_ factorRow090Cols000
  exact factorColumnsEmpty 90

private theorem factorRow091Cols000 : FactorBlock 91 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols008 : FactorBlock 91 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols016 : FactorBlock 91 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols024 : FactorBlock 91 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols032 : FactorBlock 91 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols040 : FactorBlock 91 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols048 : FactorBlock 91 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols056 : FactorBlock 91 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols064 : FactorBlock 91 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols072 : FactorBlock 91 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols080 : FactorBlock 91 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols088 : FactorBlock 91 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols096 : FactorBlock 91 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols104 : FactorBlock 91 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols112 : FactorBlock 91 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols120 : FactorBlock 91 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols128 : FactorBlock 91 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091Cols136 : FactorBlock 91 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow091 : FactorRow 91 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow091Cols136
  refine factorColumnsStep 128 8 ?_ factorRow091Cols128
  refine factorColumnsStep 120 8 ?_ factorRow091Cols120
  refine factorColumnsStep 112 8 ?_ factorRow091Cols112
  refine factorColumnsStep 104 8 ?_ factorRow091Cols104
  refine factorColumnsStep 96 8 ?_ factorRow091Cols096
  refine factorColumnsStep 88 8 ?_ factorRow091Cols088
  refine factorColumnsStep 80 8 ?_ factorRow091Cols080
  refine factorColumnsStep 72 8 ?_ factorRow091Cols072
  refine factorColumnsStep 64 8 ?_ factorRow091Cols064
  refine factorColumnsStep 56 8 ?_ factorRow091Cols056
  refine factorColumnsStep 48 8 ?_ factorRow091Cols048
  refine factorColumnsStep 40 8 ?_ factorRow091Cols040
  refine factorColumnsStep 32 8 ?_ factorRow091Cols032
  refine factorColumnsStep 24 8 ?_ factorRow091Cols024
  refine factorColumnsStep 16 8 ?_ factorRow091Cols016
  refine factorColumnsStep 8 8 ?_ factorRow091Cols008
  refine factorColumnsStep 0 8 ?_ factorRow091Cols000
  exact factorColumnsEmpty 91

private theorem factorRow092Cols000 : FactorBlock 92 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols008 : FactorBlock 92 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols016 : FactorBlock 92 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols024 : FactorBlock 92 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols032 : FactorBlock 92 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols040 : FactorBlock 92 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols048 : FactorBlock 92 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols056 : FactorBlock 92 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols064 : FactorBlock 92 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols072 : FactorBlock 92 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols080 : FactorBlock 92 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols088 : FactorBlock 92 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols096 : FactorBlock 92 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols104 : FactorBlock 92 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols112 : FactorBlock 92 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols120 : FactorBlock 92 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols128 : FactorBlock 92 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092Cols136 : FactorBlock 92 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow092 : FactorRow 92 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow092Cols136
  refine factorColumnsStep 128 8 ?_ factorRow092Cols128
  refine factorColumnsStep 120 8 ?_ factorRow092Cols120
  refine factorColumnsStep 112 8 ?_ factorRow092Cols112
  refine factorColumnsStep 104 8 ?_ factorRow092Cols104
  refine factorColumnsStep 96 8 ?_ factorRow092Cols096
  refine factorColumnsStep 88 8 ?_ factorRow092Cols088
  refine factorColumnsStep 80 8 ?_ factorRow092Cols080
  refine factorColumnsStep 72 8 ?_ factorRow092Cols072
  refine factorColumnsStep 64 8 ?_ factorRow092Cols064
  refine factorColumnsStep 56 8 ?_ factorRow092Cols056
  refine factorColumnsStep 48 8 ?_ factorRow092Cols048
  refine factorColumnsStep 40 8 ?_ factorRow092Cols040
  refine factorColumnsStep 32 8 ?_ factorRow092Cols032
  refine factorColumnsStep 24 8 ?_ factorRow092Cols024
  refine factorColumnsStep 16 8 ?_ factorRow092Cols016
  refine factorColumnsStep 8 8 ?_ factorRow092Cols008
  refine factorColumnsStep 0 8 ?_ factorRow092Cols000
  exact factorColumnsEmpty 92

private theorem factorRow093Cols000 : FactorBlock 93 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols008 : FactorBlock 93 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols016 : FactorBlock 93 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols024 : FactorBlock 93 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols032 : FactorBlock 93 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols040 : FactorBlock 93 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols048 : FactorBlock 93 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols056 : FactorBlock 93 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols064 : FactorBlock 93 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols072 : FactorBlock 93 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols080 : FactorBlock 93 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols088 : FactorBlock 93 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols096 : FactorBlock 93 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols104 : FactorBlock 93 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols112 : FactorBlock 93 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols120 : FactorBlock 93 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols128 : FactorBlock 93 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093Cols136 : FactorBlock 93 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow093 : FactorRow 93 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow093Cols136
  refine factorColumnsStep 128 8 ?_ factorRow093Cols128
  refine factorColumnsStep 120 8 ?_ factorRow093Cols120
  refine factorColumnsStep 112 8 ?_ factorRow093Cols112
  refine factorColumnsStep 104 8 ?_ factorRow093Cols104
  refine factorColumnsStep 96 8 ?_ factorRow093Cols096
  refine factorColumnsStep 88 8 ?_ factorRow093Cols088
  refine factorColumnsStep 80 8 ?_ factorRow093Cols080
  refine factorColumnsStep 72 8 ?_ factorRow093Cols072
  refine factorColumnsStep 64 8 ?_ factorRow093Cols064
  refine factorColumnsStep 56 8 ?_ factorRow093Cols056
  refine factorColumnsStep 48 8 ?_ factorRow093Cols048
  refine factorColumnsStep 40 8 ?_ factorRow093Cols040
  refine factorColumnsStep 32 8 ?_ factorRow093Cols032
  refine factorColumnsStep 24 8 ?_ factorRow093Cols024
  refine factorColumnsStep 16 8 ?_ factorRow093Cols016
  refine factorColumnsStep 8 8 ?_ factorRow093Cols008
  refine factorColumnsStep 0 8 ?_ factorRow093Cols000
  exact factorColumnsEmpty 93

private theorem factorRow094Cols000 : FactorBlock 94 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols008 : FactorBlock 94 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols016 : FactorBlock 94 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols024 : FactorBlock 94 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols032 : FactorBlock 94 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols040 : FactorBlock 94 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols048 : FactorBlock 94 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols056 : FactorBlock 94 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols064 : FactorBlock 94 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols072 : FactorBlock 94 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols080 : FactorBlock 94 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols088 : FactorBlock 94 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols096 : FactorBlock 94 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols104 : FactorBlock 94 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols112 : FactorBlock 94 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols120 : FactorBlock 94 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols128 : FactorBlock 94 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094Cols136 : FactorBlock 94 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow094 : FactorRow 94 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow094Cols136
  refine factorColumnsStep 128 8 ?_ factorRow094Cols128
  refine factorColumnsStep 120 8 ?_ factorRow094Cols120
  refine factorColumnsStep 112 8 ?_ factorRow094Cols112
  refine factorColumnsStep 104 8 ?_ factorRow094Cols104
  refine factorColumnsStep 96 8 ?_ factorRow094Cols096
  refine factorColumnsStep 88 8 ?_ factorRow094Cols088
  refine factorColumnsStep 80 8 ?_ factorRow094Cols080
  refine factorColumnsStep 72 8 ?_ factorRow094Cols072
  refine factorColumnsStep 64 8 ?_ factorRow094Cols064
  refine factorColumnsStep 56 8 ?_ factorRow094Cols056
  refine factorColumnsStep 48 8 ?_ factorRow094Cols048
  refine factorColumnsStep 40 8 ?_ factorRow094Cols040
  refine factorColumnsStep 32 8 ?_ factorRow094Cols032
  refine factorColumnsStep 24 8 ?_ factorRow094Cols024
  refine factorColumnsStep 16 8 ?_ factorRow094Cols016
  refine factorColumnsStep 8 8 ?_ factorRow094Cols008
  refine factorColumnsStep 0 8 ?_ factorRow094Cols000
  exact factorColumnsEmpty 94

private theorem factorRow095Cols000 : FactorBlock 95 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols008 : FactorBlock 95 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols016 : FactorBlock 95 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols024 : FactorBlock 95 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols032 : FactorBlock 95 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols040 : FactorBlock 95 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols048 : FactorBlock 95 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols056 : FactorBlock 95 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols064 : FactorBlock 95 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols072 : FactorBlock 95 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols080 : FactorBlock 95 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols088 : FactorBlock 95 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols096 : FactorBlock 95 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols104 : FactorBlock 95 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols112 : FactorBlock 95 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols120 : FactorBlock 95 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols128 : FactorBlock 95 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095Cols136 : FactorBlock 95 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow095 : FactorRow 95 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow095Cols136
  refine factorColumnsStep 128 8 ?_ factorRow095Cols128
  refine factorColumnsStep 120 8 ?_ factorRow095Cols120
  refine factorColumnsStep 112 8 ?_ factorRow095Cols112
  refine factorColumnsStep 104 8 ?_ factorRow095Cols104
  refine factorColumnsStep 96 8 ?_ factorRow095Cols096
  refine factorColumnsStep 88 8 ?_ factorRow095Cols088
  refine factorColumnsStep 80 8 ?_ factorRow095Cols080
  refine factorColumnsStep 72 8 ?_ factorRow095Cols072
  refine factorColumnsStep 64 8 ?_ factorRow095Cols064
  refine factorColumnsStep 56 8 ?_ factorRow095Cols056
  refine factorColumnsStep 48 8 ?_ factorRow095Cols048
  refine factorColumnsStep 40 8 ?_ factorRow095Cols040
  refine factorColumnsStep 32 8 ?_ factorRow095Cols032
  refine factorColumnsStep 24 8 ?_ factorRow095Cols024
  refine factorColumnsStep 16 8 ?_ factorRow095Cols016
  refine factorColumnsStep 8 8 ?_ factorRow095Cols008
  refine factorColumnsStep 0 8 ?_ factorRow095Cols000
  exact factorColumnsEmpty 95

private theorem factorRow096Cols000 : FactorBlock 96 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols008 : FactorBlock 96 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols016 : FactorBlock 96 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols024 : FactorBlock 96 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols032 : FactorBlock 96 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols040 : FactorBlock 96 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols048 : FactorBlock 96 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols056 : FactorBlock 96 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols064 : FactorBlock 96 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols072 : FactorBlock 96 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols080 : FactorBlock 96 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols088 : FactorBlock 96 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols096 : FactorBlock 96 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols104 : FactorBlock 96 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols112 : FactorBlock 96 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols120 : FactorBlock 96 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols128 : FactorBlock 96 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096Cols136 : FactorBlock 96 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow096 : FactorRow 96 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow096Cols136
  refine factorColumnsStep 128 8 ?_ factorRow096Cols128
  refine factorColumnsStep 120 8 ?_ factorRow096Cols120
  refine factorColumnsStep 112 8 ?_ factorRow096Cols112
  refine factorColumnsStep 104 8 ?_ factorRow096Cols104
  refine factorColumnsStep 96 8 ?_ factorRow096Cols096
  refine factorColumnsStep 88 8 ?_ factorRow096Cols088
  refine factorColumnsStep 80 8 ?_ factorRow096Cols080
  refine factorColumnsStep 72 8 ?_ factorRow096Cols072
  refine factorColumnsStep 64 8 ?_ factorRow096Cols064
  refine factorColumnsStep 56 8 ?_ factorRow096Cols056
  refine factorColumnsStep 48 8 ?_ factorRow096Cols048
  refine factorColumnsStep 40 8 ?_ factorRow096Cols040
  refine factorColumnsStep 32 8 ?_ factorRow096Cols032
  refine factorColumnsStep 24 8 ?_ factorRow096Cols024
  refine factorColumnsStep 16 8 ?_ factorRow096Cols016
  refine factorColumnsStep 8 8 ?_ factorRow096Cols008
  refine factorColumnsStep 0 8 ?_ factorRow096Cols000
  exact factorColumnsEmpty 96

private theorem factorRow097Cols000 : FactorBlock 97 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols008 : FactorBlock 97 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols016 : FactorBlock 97 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols024 : FactorBlock 97 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols032 : FactorBlock 97 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols040 : FactorBlock 97 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols048 : FactorBlock 97 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols056 : FactorBlock 97 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols064 : FactorBlock 97 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols072 : FactorBlock 97 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols080 : FactorBlock 97 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols088 : FactorBlock 97 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols096 : FactorBlock 97 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols104 : FactorBlock 97 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols112 : FactorBlock 97 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols120 : FactorBlock 97 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols128 : FactorBlock 97 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097Cols136 : FactorBlock 97 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow097 : FactorRow 97 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow097Cols136
  refine factorColumnsStep 128 8 ?_ factorRow097Cols128
  refine factorColumnsStep 120 8 ?_ factorRow097Cols120
  refine factorColumnsStep 112 8 ?_ factorRow097Cols112
  refine factorColumnsStep 104 8 ?_ factorRow097Cols104
  refine factorColumnsStep 96 8 ?_ factorRow097Cols096
  refine factorColumnsStep 88 8 ?_ factorRow097Cols088
  refine factorColumnsStep 80 8 ?_ factorRow097Cols080
  refine factorColumnsStep 72 8 ?_ factorRow097Cols072
  refine factorColumnsStep 64 8 ?_ factorRow097Cols064
  refine factorColumnsStep 56 8 ?_ factorRow097Cols056
  refine factorColumnsStep 48 8 ?_ factorRow097Cols048
  refine factorColumnsStep 40 8 ?_ factorRow097Cols040
  refine factorColumnsStep 32 8 ?_ factorRow097Cols032
  refine factorColumnsStep 24 8 ?_ factorRow097Cols024
  refine factorColumnsStep 16 8 ?_ factorRow097Cols016
  refine factorColumnsStep 8 8 ?_ factorRow097Cols008
  refine factorColumnsStep 0 8 ?_ factorRow097Cols000
  exact factorColumnsEmpty 97

private theorem factorRow098Cols000 : FactorBlock 98 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols008 : FactorBlock 98 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols016 : FactorBlock 98 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols024 : FactorBlock 98 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols032 : FactorBlock 98 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols040 : FactorBlock 98 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols048 : FactorBlock 98 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols056 : FactorBlock 98 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols064 : FactorBlock 98 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols072 : FactorBlock 98 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols080 : FactorBlock 98 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols088 : FactorBlock 98 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols096 : FactorBlock 98 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols104 : FactorBlock 98 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols112 : FactorBlock 98 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols120 : FactorBlock 98 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols128 : FactorBlock 98 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098Cols136 : FactorBlock 98 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow098 : FactorRow 98 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow098Cols136
  refine factorColumnsStep 128 8 ?_ factorRow098Cols128
  refine factorColumnsStep 120 8 ?_ factorRow098Cols120
  refine factorColumnsStep 112 8 ?_ factorRow098Cols112
  refine factorColumnsStep 104 8 ?_ factorRow098Cols104
  refine factorColumnsStep 96 8 ?_ factorRow098Cols096
  refine factorColumnsStep 88 8 ?_ factorRow098Cols088
  refine factorColumnsStep 80 8 ?_ factorRow098Cols080
  refine factorColumnsStep 72 8 ?_ factorRow098Cols072
  refine factorColumnsStep 64 8 ?_ factorRow098Cols064
  refine factorColumnsStep 56 8 ?_ factorRow098Cols056
  refine factorColumnsStep 48 8 ?_ factorRow098Cols048
  refine factorColumnsStep 40 8 ?_ factorRow098Cols040
  refine factorColumnsStep 32 8 ?_ factorRow098Cols032
  refine factorColumnsStep 24 8 ?_ factorRow098Cols024
  refine factorColumnsStep 16 8 ?_ factorRow098Cols016
  refine factorColumnsStep 8 8 ?_ factorRow098Cols008
  refine factorColumnsStep 0 8 ?_ factorRow098Cols000
  exact factorColumnsEmpty 98

private theorem factorRow099Cols000 : FactorBlock 99 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols008 : FactorBlock 99 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols016 : FactorBlock 99 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols024 : FactorBlock 99 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols032 : FactorBlock 99 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols040 : FactorBlock 99 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols048 : FactorBlock 99 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols056 : FactorBlock 99 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols064 : FactorBlock 99 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols072 : FactorBlock 99 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols080 : FactorBlock 99 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols088 : FactorBlock 99 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols096 : FactorBlock 99 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols104 : FactorBlock 99 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols112 : FactorBlock 99 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols120 : FactorBlock 99 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols128 : FactorBlock 99 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099Cols136 : FactorBlock 99 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow099 : FactorRow 99 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow099Cols136
  refine factorColumnsStep 128 8 ?_ factorRow099Cols128
  refine factorColumnsStep 120 8 ?_ factorRow099Cols120
  refine factorColumnsStep 112 8 ?_ factorRow099Cols112
  refine factorColumnsStep 104 8 ?_ factorRow099Cols104
  refine factorColumnsStep 96 8 ?_ factorRow099Cols096
  refine factorColumnsStep 88 8 ?_ factorRow099Cols088
  refine factorColumnsStep 80 8 ?_ factorRow099Cols080
  refine factorColumnsStep 72 8 ?_ factorRow099Cols072
  refine factorColumnsStep 64 8 ?_ factorRow099Cols064
  refine factorColumnsStep 56 8 ?_ factorRow099Cols056
  refine factorColumnsStep 48 8 ?_ factorRow099Cols048
  refine factorColumnsStep 40 8 ?_ factorRow099Cols040
  refine factorColumnsStep 32 8 ?_ factorRow099Cols032
  refine factorColumnsStep 24 8 ?_ factorRow099Cols024
  refine factorColumnsStep 16 8 ?_ factorRow099Cols016
  refine factorColumnsStep 8 8 ?_ factorRow099Cols008
  refine factorColumnsStep 0 8 ?_ factorRow099Cols000
  exact factorColumnsEmpty 99

private theorem factorRow100Cols000 : FactorBlock 100 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols008 : FactorBlock 100 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols016 : FactorBlock 100 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols024 : FactorBlock 100 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols032 : FactorBlock 100 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols040 : FactorBlock 100 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols048 : FactorBlock 100 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols056 : FactorBlock 100 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols064 : FactorBlock 100 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols072 : FactorBlock 100 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols080 : FactorBlock 100 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols088 : FactorBlock 100 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols096 : FactorBlock 100 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols104 : FactorBlock 100 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols112 : FactorBlock 100 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols120 : FactorBlock 100 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols128 : FactorBlock 100 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100Cols136 : FactorBlock 100 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow100 : FactorRow 100 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow100Cols136
  refine factorColumnsStep 128 8 ?_ factorRow100Cols128
  refine factorColumnsStep 120 8 ?_ factorRow100Cols120
  refine factorColumnsStep 112 8 ?_ factorRow100Cols112
  refine factorColumnsStep 104 8 ?_ factorRow100Cols104
  refine factorColumnsStep 96 8 ?_ factorRow100Cols096
  refine factorColumnsStep 88 8 ?_ factorRow100Cols088
  refine factorColumnsStep 80 8 ?_ factorRow100Cols080
  refine factorColumnsStep 72 8 ?_ factorRow100Cols072
  refine factorColumnsStep 64 8 ?_ factorRow100Cols064
  refine factorColumnsStep 56 8 ?_ factorRow100Cols056
  refine factorColumnsStep 48 8 ?_ factorRow100Cols048
  refine factorColumnsStep 40 8 ?_ factorRow100Cols040
  refine factorColumnsStep 32 8 ?_ factorRow100Cols032
  refine factorColumnsStep 24 8 ?_ factorRow100Cols024
  refine factorColumnsStep 16 8 ?_ factorRow100Cols016
  refine factorColumnsStep 8 8 ?_ factorRow100Cols008
  refine factorColumnsStep 0 8 ?_ factorRow100Cols000
  exact factorColumnsEmpty 100

private theorem factorRow101Cols000 : FactorBlock 101 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols008 : FactorBlock 101 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols016 : FactorBlock 101 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols024 : FactorBlock 101 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols032 : FactorBlock 101 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols040 : FactorBlock 101 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols048 : FactorBlock 101 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols056 : FactorBlock 101 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols064 : FactorBlock 101 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols072 : FactorBlock 101 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols080 : FactorBlock 101 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols088 : FactorBlock 101 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols096 : FactorBlock 101 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols104 : FactorBlock 101 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols112 : FactorBlock 101 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols120 : FactorBlock 101 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols128 : FactorBlock 101 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101Cols136 : FactorBlock 101 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow101 : FactorRow 101 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow101Cols136
  refine factorColumnsStep 128 8 ?_ factorRow101Cols128
  refine factorColumnsStep 120 8 ?_ factorRow101Cols120
  refine factorColumnsStep 112 8 ?_ factorRow101Cols112
  refine factorColumnsStep 104 8 ?_ factorRow101Cols104
  refine factorColumnsStep 96 8 ?_ factorRow101Cols096
  refine factorColumnsStep 88 8 ?_ factorRow101Cols088
  refine factorColumnsStep 80 8 ?_ factorRow101Cols080
  refine factorColumnsStep 72 8 ?_ factorRow101Cols072
  refine factorColumnsStep 64 8 ?_ factorRow101Cols064
  refine factorColumnsStep 56 8 ?_ factorRow101Cols056
  refine factorColumnsStep 48 8 ?_ factorRow101Cols048
  refine factorColumnsStep 40 8 ?_ factorRow101Cols040
  refine factorColumnsStep 32 8 ?_ factorRow101Cols032
  refine factorColumnsStep 24 8 ?_ factorRow101Cols024
  refine factorColumnsStep 16 8 ?_ factorRow101Cols016
  refine factorColumnsStep 8 8 ?_ factorRow101Cols008
  refine factorColumnsStep 0 8 ?_ factorRow101Cols000
  exact factorColumnsEmpty 101

private theorem factorRow102Cols000 : FactorBlock 102 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols008 : FactorBlock 102 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols016 : FactorBlock 102 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols024 : FactorBlock 102 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols032 : FactorBlock 102 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols040 : FactorBlock 102 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols048 : FactorBlock 102 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols056 : FactorBlock 102 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols064 : FactorBlock 102 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols072 : FactorBlock 102 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols080 : FactorBlock 102 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols088 : FactorBlock 102 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols096 : FactorBlock 102 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols104 : FactorBlock 102 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols112 : FactorBlock 102 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols120 : FactorBlock 102 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols128 : FactorBlock 102 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102Cols136 : FactorBlock 102 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow102 : FactorRow 102 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow102Cols136
  refine factorColumnsStep 128 8 ?_ factorRow102Cols128
  refine factorColumnsStep 120 8 ?_ factorRow102Cols120
  refine factorColumnsStep 112 8 ?_ factorRow102Cols112
  refine factorColumnsStep 104 8 ?_ factorRow102Cols104
  refine factorColumnsStep 96 8 ?_ factorRow102Cols096
  refine factorColumnsStep 88 8 ?_ factorRow102Cols088
  refine factorColumnsStep 80 8 ?_ factorRow102Cols080
  refine factorColumnsStep 72 8 ?_ factorRow102Cols072
  refine factorColumnsStep 64 8 ?_ factorRow102Cols064
  refine factorColumnsStep 56 8 ?_ factorRow102Cols056
  refine factorColumnsStep 48 8 ?_ factorRow102Cols048
  refine factorColumnsStep 40 8 ?_ factorRow102Cols040
  refine factorColumnsStep 32 8 ?_ factorRow102Cols032
  refine factorColumnsStep 24 8 ?_ factorRow102Cols024
  refine factorColumnsStep 16 8 ?_ factorRow102Cols016
  refine factorColumnsStep 8 8 ?_ factorRow102Cols008
  refine factorColumnsStep 0 8 ?_ factorRow102Cols000
  exact factorColumnsEmpty 102

private theorem factorRow103Cols000 : FactorBlock 103 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols008 : FactorBlock 103 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols016 : FactorBlock 103 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols024 : FactorBlock 103 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols032 : FactorBlock 103 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols040 : FactorBlock 103 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols048 : FactorBlock 103 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols056 : FactorBlock 103 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols064 : FactorBlock 103 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols072 : FactorBlock 103 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols080 : FactorBlock 103 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols088 : FactorBlock 103 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols096 : FactorBlock 103 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols104 : FactorBlock 103 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols112 : FactorBlock 103 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols120 : FactorBlock 103 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols128 : FactorBlock 103 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103Cols136 : FactorBlock 103 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow103 : FactorRow 103 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow103Cols136
  refine factorColumnsStep 128 8 ?_ factorRow103Cols128
  refine factorColumnsStep 120 8 ?_ factorRow103Cols120
  refine factorColumnsStep 112 8 ?_ factorRow103Cols112
  refine factorColumnsStep 104 8 ?_ factorRow103Cols104
  refine factorColumnsStep 96 8 ?_ factorRow103Cols096
  refine factorColumnsStep 88 8 ?_ factorRow103Cols088
  refine factorColumnsStep 80 8 ?_ factorRow103Cols080
  refine factorColumnsStep 72 8 ?_ factorRow103Cols072
  refine factorColumnsStep 64 8 ?_ factorRow103Cols064
  refine factorColumnsStep 56 8 ?_ factorRow103Cols056
  refine factorColumnsStep 48 8 ?_ factorRow103Cols048
  refine factorColumnsStep 40 8 ?_ factorRow103Cols040
  refine factorColumnsStep 32 8 ?_ factorRow103Cols032
  refine factorColumnsStep 24 8 ?_ factorRow103Cols024
  refine factorColumnsStep 16 8 ?_ factorRow103Cols016
  refine factorColumnsStep 8 8 ?_ factorRow103Cols008
  refine factorColumnsStep 0 8 ?_ factorRow103Cols000
  exact factorColumnsEmpty 103

private theorem factorRow104Cols000 : FactorBlock 104 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols008 : FactorBlock 104 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols016 : FactorBlock 104 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols024 : FactorBlock 104 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols032 : FactorBlock 104 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols040 : FactorBlock 104 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols048 : FactorBlock 104 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols056 : FactorBlock 104 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols064 : FactorBlock 104 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols072 : FactorBlock 104 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols080 : FactorBlock 104 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols088 : FactorBlock 104 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols096 : FactorBlock 104 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols104 : FactorBlock 104 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols112 : FactorBlock 104 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols120 : FactorBlock 104 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols128 : FactorBlock 104 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104Cols136 : FactorBlock 104 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow104 : FactorRow 104 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow104Cols136
  refine factorColumnsStep 128 8 ?_ factorRow104Cols128
  refine factorColumnsStep 120 8 ?_ factorRow104Cols120
  refine factorColumnsStep 112 8 ?_ factorRow104Cols112
  refine factorColumnsStep 104 8 ?_ factorRow104Cols104
  refine factorColumnsStep 96 8 ?_ factorRow104Cols096
  refine factorColumnsStep 88 8 ?_ factorRow104Cols088
  refine factorColumnsStep 80 8 ?_ factorRow104Cols080
  refine factorColumnsStep 72 8 ?_ factorRow104Cols072
  refine factorColumnsStep 64 8 ?_ factorRow104Cols064
  refine factorColumnsStep 56 8 ?_ factorRow104Cols056
  refine factorColumnsStep 48 8 ?_ factorRow104Cols048
  refine factorColumnsStep 40 8 ?_ factorRow104Cols040
  refine factorColumnsStep 32 8 ?_ factorRow104Cols032
  refine factorColumnsStep 24 8 ?_ factorRow104Cols024
  refine factorColumnsStep 16 8 ?_ factorRow104Cols016
  refine factorColumnsStep 8 8 ?_ factorRow104Cols008
  refine factorColumnsStep 0 8 ?_ factorRow104Cols000
  exact factorColumnsEmpty 104

private theorem factorRow105Cols000 : FactorBlock 105 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols008 : FactorBlock 105 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols016 : FactorBlock 105 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols024 : FactorBlock 105 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols032 : FactorBlock 105 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols040 : FactorBlock 105 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols048 : FactorBlock 105 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols056 : FactorBlock 105 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols064 : FactorBlock 105 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols072 : FactorBlock 105 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols080 : FactorBlock 105 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols088 : FactorBlock 105 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols096 : FactorBlock 105 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols104 : FactorBlock 105 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols112 : FactorBlock 105 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols120 : FactorBlock 105 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols128 : FactorBlock 105 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105Cols136 : FactorBlock 105 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow105 : FactorRow 105 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow105Cols136
  refine factorColumnsStep 128 8 ?_ factorRow105Cols128
  refine factorColumnsStep 120 8 ?_ factorRow105Cols120
  refine factorColumnsStep 112 8 ?_ factorRow105Cols112
  refine factorColumnsStep 104 8 ?_ factorRow105Cols104
  refine factorColumnsStep 96 8 ?_ factorRow105Cols096
  refine factorColumnsStep 88 8 ?_ factorRow105Cols088
  refine factorColumnsStep 80 8 ?_ factorRow105Cols080
  refine factorColumnsStep 72 8 ?_ factorRow105Cols072
  refine factorColumnsStep 64 8 ?_ factorRow105Cols064
  refine factorColumnsStep 56 8 ?_ factorRow105Cols056
  refine factorColumnsStep 48 8 ?_ factorRow105Cols048
  refine factorColumnsStep 40 8 ?_ factorRow105Cols040
  refine factorColumnsStep 32 8 ?_ factorRow105Cols032
  refine factorColumnsStep 24 8 ?_ factorRow105Cols024
  refine factorColumnsStep 16 8 ?_ factorRow105Cols016
  refine factorColumnsStep 8 8 ?_ factorRow105Cols008
  refine factorColumnsStep 0 8 ?_ factorRow105Cols000
  exact factorColumnsEmpty 105

private theorem factorRow106Cols000 : FactorBlock 106 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols008 : FactorBlock 106 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols016 : FactorBlock 106 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols024 : FactorBlock 106 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols032 : FactorBlock 106 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols040 : FactorBlock 106 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols048 : FactorBlock 106 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols056 : FactorBlock 106 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols064 : FactorBlock 106 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols072 : FactorBlock 106 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols080 : FactorBlock 106 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols088 : FactorBlock 106 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols096 : FactorBlock 106 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols104 : FactorBlock 106 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols112 : FactorBlock 106 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols120 : FactorBlock 106 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols128 : FactorBlock 106 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106Cols136 : FactorBlock 106 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow106 : FactorRow 106 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow106Cols136
  refine factorColumnsStep 128 8 ?_ factorRow106Cols128
  refine factorColumnsStep 120 8 ?_ factorRow106Cols120
  refine factorColumnsStep 112 8 ?_ factorRow106Cols112
  refine factorColumnsStep 104 8 ?_ factorRow106Cols104
  refine factorColumnsStep 96 8 ?_ factorRow106Cols096
  refine factorColumnsStep 88 8 ?_ factorRow106Cols088
  refine factorColumnsStep 80 8 ?_ factorRow106Cols080
  refine factorColumnsStep 72 8 ?_ factorRow106Cols072
  refine factorColumnsStep 64 8 ?_ factorRow106Cols064
  refine factorColumnsStep 56 8 ?_ factorRow106Cols056
  refine factorColumnsStep 48 8 ?_ factorRow106Cols048
  refine factorColumnsStep 40 8 ?_ factorRow106Cols040
  refine factorColumnsStep 32 8 ?_ factorRow106Cols032
  refine factorColumnsStep 24 8 ?_ factorRow106Cols024
  refine factorColumnsStep 16 8 ?_ factorRow106Cols016
  refine factorColumnsStep 8 8 ?_ factorRow106Cols008
  refine factorColumnsStep 0 8 ?_ factorRow106Cols000
  exact factorColumnsEmpty 106

private theorem factorRow107Cols000 : FactorBlock 107 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols008 : FactorBlock 107 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols016 : FactorBlock 107 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols024 : FactorBlock 107 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols032 : FactorBlock 107 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols040 : FactorBlock 107 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols048 : FactorBlock 107 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols056 : FactorBlock 107 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols064 : FactorBlock 107 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols072 : FactorBlock 107 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols080 : FactorBlock 107 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols088 : FactorBlock 107 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols096 : FactorBlock 107 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols104 : FactorBlock 107 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols112 : FactorBlock 107 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols120 : FactorBlock 107 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols128 : FactorBlock 107 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107Cols136 : FactorBlock 107 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow107 : FactorRow 107 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow107Cols136
  refine factorColumnsStep 128 8 ?_ factorRow107Cols128
  refine factorColumnsStep 120 8 ?_ factorRow107Cols120
  refine factorColumnsStep 112 8 ?_ factorRow107Cols112
  refine factorColumnsStep 104 8 ?_ factorRow107Cols104
  refine factorColumnsStep 96 8 ?_ factorRow107Cols096
  refine factorColumnsStep 88 8 ?_ factorRow107Cols088
  refine factorColumnsStep 80 8 ?_ factorRow107Cols080
  refine factorColumnsStep 72 8 ?_ factorRow107Cols072
  refine factorColumnsStep 64 8 ?_ factorRow107Cols064
  refine factorColumnsStep 56 8 ?_ factorRow107Cols056
  refine factorColumnsStep 48 8 ?_ factorRow107Cols048
  refine factorColumnsStep 40 8 ?_ factorRow107Cols040
  refine factorColumnsStep 32 8 ?_ factorRow107Cols032
  refine factorColumnsStep 24 8 ?_ factorRow107Cols024
  refine factorColumnsStep 16 8 ?_ factorRow107Cols016
  refine factorColumnsStep 8 8 ?_ factorRow107Cols008
  refine factorColumnsStep 0 8 ?_ factorRow107Cols000
  exact factorColumnsEmpty 107

private theorem factorRow108Cols000 : FactorBlock 108 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols008 : FactorBlock 108 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols016 : FactorBlock 108 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols024 : FactorBlock 108 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols032 : FactorBlock 108 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols040 : FactorBlock 108 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols048 : FactorBlock 108 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols056 : FactorBlock 108 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols064 : FactorBlock 108 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols072 : FactorBlock 108 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols080 : FactorBlock 108 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols088 : FactorBlock 108 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols096 : FactorBlock 108 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols104 : FactorBlock 108 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols112 : FactorBlock 108 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols120 : FactorBlock 108 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols128 : FactorBlock 108 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108Cols136 : FactorBlock 108 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow108 : FactorRow 108 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow108Cols136
  refine factorColumnsStep 128 8 ?_ factorRow108Cols128
  refine factorColumnsStep 120 8 ?_ factorRow108Cols120
  refine factorColumnsStep 112 8 ?_ factorRow108Cols112
  refine factorColumnsStep 104 8 ?_ factorRow108Cols104
  refine factorColumnsStep 96 8 ?_ factorRow108Cols096
  refine factorColumnsStep 88 8 ?_ factorRow108Cols088
  refine factorColumnsStep 80 8 ?_ factorRow108Cols080
  refine factorColumnsStep 72 8 ?_ factorRow108Cols072
  refine factorColumnsStep 64 8 ?_ factorRow108Cols064
  refine factorColumnsStep 56 8 ?_ factorRow108Cols056
  refine factorColumnsStep 48 8 ?_ factorRow108Cols048
  refine factorColumnsStep 40 8 ?_ factorRow108Cols040
  refine factorColumnsStep 32 8 ?_ factorRow108Cols032
  refine factorColumnsStep 24 8 ?_ factorRow108Cols024
  refine factorColumnsStep 16 8 ?_ factorRow108Cols016
  refine factorColumnsStep 8 8 ?_ factorRow108Cols008
  refine factorColumnsStep 0 8 ?_ factorRow108Cols000
  exact factorColumnsEmpty 108

private theorem factorRow109Cols000 : FactorBlock 109 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols008 : FactorBlock 109 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols016 : FactorBlock 109 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols024 : FactorBlock 109 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols032 : FactorBlock 109 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols040 : FactorBlock 109 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols048 : FactorBlock 109 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols056 : FactorBlock 109 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols064 : FactorBlock 109 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols072 : FactorBlock 109 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols080 : FactorBlock 109 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols088 : FactorBlock 109 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols096 : FactorBlock 109 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols104 : FactorBlock 109 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols112 : FactorBlock 109 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols120 : FactorBlock 109 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols128 : FactorBlock 109 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109Cols136 : FactorBlock 109 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow109 : FactorRow 109 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow109Cols136
  refine factorColumnsStep 128 8 ?_ factorRow109Cols128
  refine factorColumnsStep 120 8 ?_ factorRow109Cols120
  refine factorColumnsStep 112 8 ?_ factorRow109Cols112
  refine factorColumnsStep 104 8 ?_ factorRow109Cols104
  refine factorColumnsStep 96 8 ?_ factorRow109Cols096
  refine factorColumnsStep 88 8 ?_ factorRow109Cols088
  refine factorColumnsStep 80 8 ?_ factorRow109Cols080
  refine factorColumnsStep 72 8 ?_ factorRow109Cols072
  refine factorColumnsStep 64 8 ?_ factorRow109Cols064
  refine factorColumnsStep 56 8 ?_ factorRow109Cols056
  refine factorColumnsStep 48 8 ?_ factorRow109Cols048
  refine factorColumnsStep 40 8 ?_ factorRow109Cols040
  refine factorColumnsStep 32 8 ?_ factorRow109Cols032
  refine factorColumnsStep 24 8 ?_ factorRow109Cols024
  refine factorColumnsStep 16 8 ?_ factorRow109Cols016
  refine factorColumnsStep 8 8 ?_ factorRow109Cols008
  refine factorColumnsStep 0 8 ?_ factorRow109Cols000
  exact factorColumnsEmpty 109

private theorem factorRow110Cols000 : FactorBlock 110 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols008 : FactorBlock 110 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols016 : FactorBlock 110 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols024 : FactorBlock 110 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols032 : FactorBlock 110 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols040 : FactorBlock 110 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols048 : FactorBlock 110 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols056 : FactorBlock 110 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols064 : FactorBlock 110 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols072 : FactorBlock 110 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols080 : FactorBlock 110 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols088 : FactorBlock 110 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols096 : FactorBlock 110 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols104 : FactorBlock 110 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols112 : FactorBlock 110 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols120 : FactorBlock 110 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols128 : FactorBlock 110 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110Cols136 : FactorBlock 110 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow110 : FactorRow 110 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow110Cols136
  refine factorColumnsStep 128 8 ?_ factorRow110Cols128
  refine factorColumnsStep 120 8 ?_ factorRow110Cols120
  refine factorColumnsStep 112 8 ?_ factorRow110Cols112
  refine factorColumnsStep 104 8 ?_ factorRow110Cols104
  refine factorColumnsStep 96 8 ?_ factorRow110Cols096
  refine factorColumnsStep 88 8 ?_ factorRow110Cols088
  refine factorColumnsStep 80 8 ?_ factorRow110Cols080
  refine factorColumnsStep 72 8 ?_ factorRow110Cols072
  refine factorColumnsStep 64 8 ?_ factorRow110Cols064
  refine factorColumnsStep 56 8 ?_ factorRow110Cols056
  refine factorColumnsStep 48 8 ?_ factorRow110Cols048
  refine factorColumnsStep 40 8 ?_ factorRow110Cols040
  refine factorColumnsStep 32 8 ?_ factorRow110Cols032
  refine factorColumnsStep 24 8 ?_ factorRow110Cols024
  refine factorColumnsStep 16 8 ?_ factorRow110Cols016
  refine factorColumnsStep 8 8 ?_ factorRow110Cols008
  refine factorColumnsStep 0 8 ?_ factorRow110Cols000
  exact factorColumnsEmpty 110

private theorem factorRow111Cols000 : FactorBlock 111 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols008 : FactorBlock 111 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols016 : FactorBlock 111 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols024 : FactorBlock 111 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols032 : FactorBlock 111 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols040 : FactorBlock 111 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols048 : FactorBlock 111 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols056 : FactorBlock 111 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols064 : FactorBlock 111 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols072 : FactorBlock 111 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols080 : FactorBlock 111 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols088 : FactorBlock 111 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols096 : FactorBlock 111 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols104 : FactorBlock 111 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols112 : FactorBlock 111 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols120 : FactorBlock 111 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols128 : FactorBlock 111 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111Cols136 : FactorBlock 111 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow111 : FactorRow 111 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow111Cols136
  refine factorColumnsStep 128 8 ?_ factorRow111Cols128
  refine factorColumnsStep 120 8 ?_ factorRow111Cols120
  refine factorColumnsStep 112 8 ?_ factorRow111Cols112
  refine factorColumnsStep 104 8 ?_ factorRow111Cols104
  refine factorColumnsStep 96 8 ?_ factorRow111Cols096
  refine factorColumnsStep 88 8 ?_ factorRow111Cols088
  refine factorColumnsStep 80 8 ?_ factorRow111Cols080
  refine factorColumnsStep 72 8 ?_ factorRow111Cols072
  refine factorColumnsStep 64 8 ?_ factorRow111Cols064
  refine factorColumnsStep 56 8 ?_ factorRow111Cols056
  refine factorColumnsStep 48 8 ?_ factorRow111Cols048
  refine factorColumnsStep 40 8 ?_ factorRow111Cols040
  refine factorColumnsStep 32 8 ?_ factorRow111Cols032
  refine factorColumnsStep 24 8 ?_ factorRow111Cols024
  refine factorColumnsStep 16 8 ?_ factorRow111Cols016
  refine factorColumnsStep 8 8 ?_ factorRow111Cols008
  refine factorColumnsStep 0 8 ?_ factorRow111Cols000
  exact factorColumnsEmpty 111

private theorem factorRow112Cols000 : FactorBlock 112 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols008 : FactorBlock 112 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols016 : FactorBlock 112 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols024 : FactorBlock 112 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols032 : FactorBlock 112 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols040 : FactorBlock 112 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols048 : FactorBlock 112 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols056 : FactorBlock 112 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols064 : FactorBlock 112 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols072 : FactorBlock 112 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols080 : FactorBlock 112 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols088 : FactorBlock 112 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols096 : FactorBlock 112 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols104 : FactorBlock 112 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols112 : FactorBlock 112 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols120 : FactorBlock 112 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols128 : FactorBlock 112 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112Cols136 : FactorBlock 112 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow112 : FactorRow 112 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow112Cols136
  refine factorColumnsStep 128 8 ?_ factorRow112Cols128
  refine factorColumnsStep 120 8 ?_ factorRow112Cols120
  refine factorColumnsStep 112 8 ?_ factorRow112Cols112
  refine factorColumnsStep 104 8 ?_ factorRow112Cols104
  refine factorColumnsStep 96 8 ?_ factorRow112Cols096
  refine factorColumnsStep 88 8 ?_ factorRow112Cols088
  refine factorColumnsStep 80 8 ?_ factorRow112Cols080
  refine factorColumnsStep 72 8 ?_ factorRow112Cols072
  refine factorColumnsStep 64 8 ?_ factorRow112Cols064
  refine factorColumnsStep 56 8 ?_ factorRow112Cols056
  refine factorColumnsStep 48 8 ?_ factorRow112Cols048
  refine factorColumnsStep 40 8 ?_ factorRow112Cols040
  refine factorColumnsStep 32 8 ?_ factorRow112Cols032
  refine factorColumnsStep 24 8 ?_ factorRow112Cols024
  refine factorColumnsStep 16 8 ?_ factorRow112Cols016
  refine factorColumnsStep 8 8 ?_ factorRow112Cols008
  refine factorColumnsStep 0 8 ?_ factorRow112Cols000
  exact factorColumnsEmpty 112

private theorem factorRow113Cols000 : FactorBlock 113 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols008 : FactorBlock 113 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols016 : FactorBlock 113 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols024 : FactorBlock 113 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols032 : FactorBlock 113 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols040 : FactorBlock 113 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols048 : FactorBlock 113 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols056 : FactorBlock 113 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols064 : FactorBlock 113 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols072 : FactorBlock 113 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols080 : FactorBlock 113 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols088 : FactorBlock 113 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols096 : FactorBlock 113 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols104 : FactorBlock 113 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols112 : FactorBlock 113 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols120 : FactorBlock 113 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols128 : FactorBlock 113 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113Cols136 : FactorBlock 113 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow113 : FactorRow 113 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow113Cols136
  refine factorColumnsStep 128 8 ?_ factorRow113Cols128
  refine factorColumnsStep 120 8 ?_ factorRow113Cols120
  refine factorColumnsStep 112 8 ?_ factorRow113Cols112
  refine factorColumnsStep 104 8 ?_ factorRow113Cols104
  refine factorColumnsStep 96 8 ?_ factorRow113Cols096
  refine factorColumnsStep 88 8 ?_ factorRow113Cols088
  refine factorColumnsStep 80 8 ?_ factorRow113Cols080
  refine factorColumnsStep 72 8 ?_ factorRow113Cols072
  refine factorColumnsStep 64 8 ?_ factorRow113Cols064
  refine factorColumnsStep 56 8 ?_ factorRow113Cols056
  refine factorColumnsStep 48 8 ?_ factorRow113Cols048
  refine factorColumnsStep 40 8 ?_ factorRow113Cols040
  refine factorColumnsStep 32 8 ?_ factorRow113Cols032
  refine factorColumnsStep 24 8 ?_ factorRow113Cols024
  refine factorColumnsStep 16 8 ?_ factorRow113Cols016
  refine factorColumnsStep 8 8 ?_ factorRow113Cols008
  refine factorColumnsStep 0 8 ?_ factorRow113Cols000
  exact factorColumnsEmpty 113

private theorem factorRow114Cols000 : FactorBlock 114 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols008 : FactorBlock 114 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols016 : FactorBlock 114 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols024 : FactorBlock 114 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols032 : FactorBlock 114 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols040 : FactorBlock 114 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols048 : FactorBlock 114 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols056 : FactorBlock 114 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols064 : FactorBlock 114 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols072 : FactorBlock 114 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols080 : FactorBlock 114 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols088 : FactorBlock 114 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols096 : FactorBlock 114 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols104 : FactorBlock 114 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols112 : FactorBlock 114 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols120 : FactorBlock 114 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols128 : FactorBlock 114 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114Cols136 : FactorBlock 114 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow114 : FactorRow 114 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow114Cols136
  refine factorColumnsStep 128 8 ?_ factorRow114Cols128
  refine factorColumnsStep 120 8 ?_ factorRow114Cols120
  refine factorColumnsStep 112 8 ?_ factorRow114Cols112
  refine factorColumnsStep 104 8 ?_ factorRow114Cols104
  refine factorColumnsStep 96 8 ?_ factorRow114Cols096
  refine factorColumnsStep 88 8 ?_ factorRow114Cols088
  refine factorColumnsStep 80 8 ?_ factorRow114Cols080
  refine factorColumnsStep 72 8 ?_ factorRow114Cols072
  refine factorColumnsStep 64 8 ?_ factorRow114Cols064
  refine factorColumnsStep 56 8 ?_ factorRow114Cols056
  refine factorColumnsStep 48 8 ?_ factorRow114Cols048
  refine factorColumnsStep 40 8 ?_ factorRow114Cols040
  refine factorColumnsStep 32 8 ?_ factorRow114Cols032
  refine factorColumnsStep 24 8 ?_ factorRow114Cols024
  refine factorColumnsStep 16 8 ?_ factorRow114Cols016
  refine factorColumnsStep 8 8 ?_ factorRow114Cols008
  refine factorColumnsStep 0 8 ?_ factorRow114Cols000
  exact factorColumnsEmpty 114

private theorem factorRow115Cols000 : FactorBlock 115 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols008 : FactorBlock 115 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols016 : FactorBlock 115 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols024 : FactorBlock 115 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols032 : FactorBlock 115 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols040 : FactorBlock 115 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols048 : FactorBlock 115 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols056 : FactorBlock 115 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols064 : FactorBlock 115 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols072 : FactorBlock 115 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols080 : FactorBlock 115 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols088 : FactorBlock 115 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols096 : FactorBlock 115 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols104 : FactorBlock 115 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols112 : FactorBlock 115 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols120 : FactorBlock 115 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols128 : FactorBlock 115 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115Cols136 : FactorBlock 115 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow115 : FactorRow 115 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow115Cols136
  refine factorColumnsStep 128 8 ?_ factorRow115Cols128
  refine factorColumnsStep 120 8 ?_ factorRow115Cols120
  refine factorColumnsStep 112 8 ?_ factorRow115Cols112
  refine factorColumnsStep 104 8 ?_ factorRow115Cols104
  refine factorColumnsStep 96 8 ?_ factorRow115Cols096
  refine factorColumnsStep 88 8 ?_ factorRow115Cols088
  refine factorColumnsStep 80 8 ?_ factorRow115Cols080
  refine factorColumnsStep 72 8 ?_ factorRow115Cols072
  refine factorColumnsStep 64 8 ?_ factorRow115Cols064
  refine factorColumnsStep 56 8 ?_ factorRow115Cols056
  refine factorColumnsStep 48 8 ?_ factorRow115Cols048
  refine factorColumnsStep 40 8 ?_ factorRow115Cols040
  refine factorColumnsStep 32 8 ?_ factorRow115Cols032
  refine factorColumnsStep 24 8 ?_ factorRow115Cols024
  refine factorColumnsStep 16 8 ?_ factorRow115Cols016
  refine factorColumnsStep 8 8 ?_ factorRow115Cols008
  refine factorColumnsStep 0 8 ?_ factorRow115Cols000
  exact factorColumnsEmpty 115

private theorem factorRow116Cols000 : FactorBlock 116 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols008 : FactorBlock 116 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols016 : FactorBlock 116 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols024 : FactorBlock 116 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols032 : FactorBlock 116 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols040 : FactorBlock 116 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols048 : FactorBlock 116 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols056 : FactorBlock 116 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols064 : FactorBlock 116 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols072 : FactorBlock 116 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols080 : FactorBlock 116 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols088 : FactorBlock 116 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols096 : FactorBlock 116 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols104 : FactorBlock 116 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols112 : FactorBlock 116 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols120 : FactorBlock 116 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols128 : FactorBlock 116 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116Cols136 : FactorBlock 116 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow116 : FactorRow 116 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow116Cols136
  refine factorColumnsStep 128 8 ?_ factorRow116Cols128
  refine factorColumnsStep 120 8 ?_ factorRow116Cols120
  refine factorColumnsStep 112 8 ?_ factorRow116Cols112
  refine factorColumnsStep 104 8 ?_ factorRow116Cols104
  refine factorColumnsStep 96 8 ?_ factorRow116Cols096
  refine factorColumnsStep 88 8 ?_ factorRow116Cols088
  refine factorColumnsStep 80 8 ?_ factorRow116Cols080
  refine factorColumnsStep 72 8 ?_ factorRow116Cols072
  refine factorColumnsStep 64 8 ?_ factorRow116Cols064
  refine factorColumnsStep 56 8 ?_ factorRow116Cols056
  refine factorColumnsStep 48 8 ?_ factorRow116Cols048
  refine factorColumnsStep 40 8 ?_ factorRow116Cols040
  refine factorColumnsStep 32 8 ?_ factorRow116Cols032
  refine factorColumnsStep 24 8 ?_ factorRow116Cols024
  refine factorColumnsStep 16 8 ?_ factorRow116Cols016
  refine factorColumnsStep 8 8 ?_ factorRow116Cols008
  refine factorColumnsStep 0 8 ?_ factorRow116Cols000
  exact factorColumnsEmpty 116

private theorem factorRow117Cols000 : FactorBlock 117 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols008 : FactorBlock 117 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols016 : FactorBlock 117 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols024 : FactorBlock 117 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols032 : FactorBlock 117 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols040 : FactorBlock 117 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols048 : FactorBlock 117 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols056 : FactorBlock 117 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols064 : FactorBlock 117 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols072 : FactorBlock 117 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols080 : FactorBlock 117 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols088 : FactorBlock 117 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols096 : FactorBlock 117 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols104 : FactorBlock 117 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols112 : FactorBlock 117 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols120 : FactorBlock 117 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols128 : FactorBlock 117 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117Cols136 : FactorBlock 117 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow117 : FactorRow 117 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow117Cols136
  refine factorColumnsStep 128 8 ?_ factorRow117Cols128
  refine factorColumnsStep 120 8 ?_ factorRow117Cols120
  refine factorColumnsStep 112 8 ?_ factorRow117Cols112
  refine factorColumnsStep 104 8 ?_ factorRow117Cols104
  refine factorColumnsStep 96 8 ?_ factorRow117Cols096
  refine factorColumnsStep 88 8 ?_ factorRow117Cols088
  refine factorColumnsStep 80 8 ?_ factorRow117Cols080
  refine factorColumnsStep 72 8 ?_ factorRow117Cols072
  refine factorColumnsStep 64 8 ?_ factorRow117Cols064
  refine factorColumnsStep 56 8 ?_ factorRow117Cols056
  refine factorColumnsStep 48 8 ?_ factorRow117Cols048
  refine factorColumnsStep 40 8 ?_ factorRow117Cols040
  refine factorColumnsStep 32 8 ?_ factorRow117Cols032
  refine factorColumnsStep 24 8 ?_ factorRow117Cols024
  refine factorColumnsStep 16 8 ?_ factorRow117Cols016
  refine factorColumnsStep 8 8 ?_ factorRow117Cols008
  refine factorColumnsStep 0 8 ?_ factorRow117Cols000
  exact factorColumnsEmpty 117

private theorem factorRow118Cols000 : FactorBlock 118 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols008 : FactorBlock 118 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols016 : FactorBlock 118 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols024 : FactorBlock 118 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols032 : FactorBlock 118 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols040 : FactorBlock 118 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols048 : FactorBlock 118 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols056 : FactorBlock 118 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols064 : FactorBlock 118 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols072 : FactorBlock 118 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols080 : FactorBlock 118 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols088 : FactorBlock 118 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols096 : FactorBlock 118 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols104 : FactorBlock 118 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols112 : FactorBlock 118 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols120 : FactorBlock 118 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols128 : FactorBlock 118 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118Cols136 : FactorBlock 118 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow118 : FactorRow 118 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow118Cols136
  refine factorColumnsStep 128 8 ?_ factorRow118Cols128
  refine factorColumnsStep 120 8 ?_ factorRow118Cols120
  refine factorColumnsStep 112 8 ?_ factorRow118Cols112
  refine factorColumnsStep 104 8 ?_ factorRow118Cols104
  refine factorColumnsStep 96 8 ?_ factorRow118Cols096
  refine factorColumnsStep 88 8 ?_ factorRow118Cols088
  refine factorColumnsStep 80 8 ?_ factorRow118Cols080
  refine factorColumnsStep 72 8 ?_ factorRow118Cols072
  refine factorColumnsStep 64 8 ?_ factorRow118Cols064
  refine factorColumnsStep 56 8 ?_ factorRow118Cols056
  refine factorColumnsStep 48 8 ?_ factorRow118Cols048
  refine factorColumnsStep 40 8 ?_ factorRow118Cols040
  refine factorColumnsStep 32 8 ?_ factorRow118Cols032
  refine factorColumnsStep 24 8 ?_ factorRow118Cols024
  refine factorColumnsStep 16 8 ?_ factorRow118Cols016
  refine factorColumnsStep 8 8 ?_ factorRow118Cols008
  refine factorColumnsStep 0 8 ?_ factorRow118Cols000
  exact factorColumnsEmpty 118

private theorem factorRow119Cols000 : FactorBlock 119 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols008 : FactorBlock 119 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols016 : FactorBlock 119 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols024 : FactorBlock 119 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols032 : FactorBlock 119 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols040 : FactorBlock 119 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols048 : FactorBlock 119 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols056 : FactorBlock 119 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols064 : FactorBlock 119 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols072 : FactorBlock 119 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols080 : FactorBlock 119 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols088 : FactorBlock 119 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols096 : FactorBlock 119 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols104 : FactorBlock 119 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols112 : FactorBlock 119 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols120 : FactorBlock 119 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols128 : FactorBlock 119 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119Cols136 : FactorBlock 119 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow119 : FactorRow 119 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow119Cols136
  refine factorColumnsStep 128 8 ?_ factorRow119Cols128
  refine factorColumnsStep 120 8 ?_ factorRow119Cols120
  refine factorColumnsStep 112 8 ?_ factorRow119Cols112
  refine factorColumnsStep 104 8 ?_ factorRow119Cols104
  refine factorColumnsStep 96 8 ?_ factorRow119Cols096
  refine factorColumnsStep 88 8 ?_ factorRow119Cols088
  refine factorColumnsStep 80 8 ?_ factorRow119Cols080
  refine factorColumnsStep 72 8 ?_ factorRow119Cols072
  refine factorColumnsStep 64 8 ?_ factorRow119Cols064
  refine factorColumnsStep 56 8 ?_ factorRow119Cols056
  refine factorColumnsStep 48 8 ?_ factorRow119Cols048
  refine factorColumnsStep 40 8 ?_ factorRow119Cols040
  refine factorColumnsStep 32 8 ?_ factorRow119Cols032
  refine factorColumnsStep 24 8 ?_ factorRow119Cols024
  refine factorColumnsStep 16 8 ?_ factorRow119Cols016
  refine factorColumnsStep 8 8 ?_ factorRow119Cols008
  refine factorColumnsStep 0 8 ?_ factorRow119Cols000
  exact factorColumnsEmpty 119

private theorem factorRow120Cols000 : FactorBlock 120 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols008 : FactorBlock 120 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols016 : FactorBlock 120 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols024 : FactorBlock 120 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols032 : FactorBlock 120 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols040 : FactorBlock 120 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols048 : FactorBlock 120 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols056 : FactorBlock 120 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols064 : FactorBlock 120 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols072 : FactorBlock 120 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols080 : FactorBlock 120 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols088 : FactorBlock 120 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols096 : FactorBlock 120 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols104 : FactorBlock 120 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols112 : FactorBlock 120 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols120 : FactorBlock 120 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols128 : FactorBlock 120 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120Cols136 : FactorBlock 120 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow120 : FactorRow 120 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow120Cols136
  refine factorColumnsStep 128 8 ?_ factorRow120Cols128
  refine factorColumnsStep 120 8 ?_ factorRow120Cols120
  refine factorColumnsStep 112 8 ?_ factorRow120Cols112
  refine factorColumnsStep 104 8 ?_ factorRow120Cols104
  refine factorColumnsStep 96 8 ?_ factorRow120Cols096
  refine factorColumnsStep 88 8 ?_ factorRow120Cols088
  refine factorColumnsStep 80 8 ?_ factorRow120Cols080
  refine factorColumnsStep 72 8 ?_ factorRow120Cols072
  refine factorColumnsStep 64 8 ?_ factorRow120Cols064
  refine factorColumnsStep 56 8 ?_ factorRow120Cols056
  refine factorColumnsStep 48 8 ?_ factorRow120Cols048
  refine factorColumnsStep 40 8 ?_ factorRow120Cols040
  refine factorColumnsStep 32 8 ?_ factorRow120Cols032
  refine factorColumnsStep 24 8 ?_ factorRow120Cols024
  refine factorColumnsStep 16 8 ?_ factorRow120Cols016
  refine factorColumnsStep 8 8 ?_ factorRow120Cols008
  refine factorColumnsStep 0 8 ?_ factorRow120Cols000
  exact factorColumnsEmpty 120

private theorem factorRow121Cols000 : FactorBlock 121 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols008 : FactorBlock 121 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols016 : FactorBlock 121 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols024 : FactorBlock 121 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols032 : FactorBlock 121 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols040 : FactorBlock 121 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols048 : FactorBlock 121 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols056 : FactorBlock 121 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols064 : FactorBlock 121 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols072 : FactorBlock 121 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols080 : FactorBlock 121 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols088 : FactorBlock 121 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols096 : FactorBlock 121 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols104 : FactorBlock 121 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols112 : FactorBlock 121 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols120 : FactorBlock 121 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols128 : FactorBlock 121 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121Cols136 : FactorBlock 121 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow121 : FactorRow 121 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow121Cols136
  refine factorColumnsStep 128 8 ?_ factorRow121Cols128
  refine factorColumnsStep 120 8 ?_ factorRow121Cols120
  refine factorColumnsStep 112 8 ?_ factorRow121Cols112
  refine factorColumnsStep 104 8 ?_ factorRow121Cols104
  refine factorColumnsStep 96 8 ?_ factorRow121Cols096
  refine factorColumnsStep 88 8 ?_ factorRow121Cols088
  refine factorColumnsStep 80 8 ?_ factorRow121Cols080
  refine factorColumnsStep 72 8 ?_ factorRow121Cols072
  refine factorColumnsStep 64 8 ?_ factorRow121Cols064
  refine factorColumnsStep 56 8 ?_ factorRow121Cols056
  refine factorColumnsStep 48 8 ?_ factorRow121Cols048
  refine factorColumnsStep 40 8 ?_ factorRow121Cols040
  refine factorColumnsStep 32 8 ?_ factorRow121Cols032
  refine factorColumnsStep 24 8 ?_ factorRow121Cols024
  refine factorColumnsStep 16 8 ?_ factorRow121Cols016
  refine factorColumnsStep 8 8 ?_ factorRow121Cols008
  refine factorColumnsStep 0 8 ?_ factorRow121Cols000
  exact factorColumnsEmpty 121

private theorem factorRow122Cols000 : FactorBlock 122 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols008 : FactorBlock 122 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols016 : FactorBlock 122 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols024 : FactorBlock 122 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols032 : FactorBlock 122 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols040 : FactorBlock 122 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols048 : FactorBlock 122 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols056 : FactorBlock 122 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols064 : FactorBlock 122 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols072 : FactorBlock 122 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols080 : FactorBlock 122 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols088 : FactorBlock 122 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols096 : FactorBlock 122 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols104 : FactorBlock 122 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols112 : FactorBlock 122 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols120 : FactorBlock 122 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols128 : FactorBlock 122 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122Cols136 : FactorBlock 122 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow122 : FactorRow 122 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow122Cols136
  refine factorColumnsStep 128 8 ?_ factorRow122Cols128
  refine factorColumnsStep 120 8 ?_ factorRow122Cols120
  refine factorColumnsStep 112 8 ?_ factorRow122Cols112
  refine factorColumnsStep 104 8 ?_ factorRow122Cols104
  refine factorColumnsStep 96 8 ?_ factorRow122Cols096
  refine factorColumnsStep 88 8 ?_ factorRow122Cols088
  refine factorColumnsStep 80 8 ?_ factorRow122Cols080
  refine factorColumnsStep 72 8 ?_ factorRow122Cols072
  refine factorColumnsStep 64 8 ?_ factorRow122Cols064
  refine factorColumnsStep 56 8 ?_ factorRow122Cols056
  refine factorColumnsStep 48 8 ?_ factorRow122Cols048
  refine factorColumnsStep 40 8 ?_ factorRow122Cols040
  refine factorColumnsStep 32 8 ?_ factorRow122Cols032
  refine factorColumnsStep 24 8 ?_ factorRow122Cols024
  refine factorColumnsStep 16 8 ?_ factorRow122Cols016
  refine factorColumnsStep 8 8 ?_ factorRow122Cols008
  refine factorColumnsStep 0 8 ?_ factorRow122Cols000
  exact factorColumnsEmpty 122

private theorem factorRow123Cols000 : FactorBlock 123 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols008 : FactorBlock 123 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols016 : FactorBlock 123 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols024 : FactorBlock 123 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols032 : FactorBlock 123 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols040 : FactorBlock 123 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols048 : FactorBlock 123 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols056 : FactorBlock 123 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols064 : FactorBlock 123 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols072 : FactorBlock 123 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols080 : FactorBlock 123 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols088 : FactorBlock 123 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols096 : FactorBlock 123 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols104 : FactorBlock 123 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols112 : FactorBlock 123 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols120 : FactorBlock 123 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols128 : FactorBlock 123 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123Cols136 : FactorBlock 123 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow123 : FactorRow 123 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow123Cols136
  refine factorColumnsStep 128 8 ?_ factorRow123Cols128
  refine factorColumnsStep 120 8 ?_ factorRow123Cols120
  refine factorColumnsStep 112 8 ?_ factorRow123Cols112
  refine factorColumnsStep 104 8 ?_ factorRow123Cols104
  refine factorColumnsStep 96 8 ?_ factorRow123Cols096
  refine factorColumnsStep 88 8 ?_ factorRow123Cols088
  refine factorColumnsStep 80 8 ?_ factorRow123Cols080
  refine factorColumnsStep 72 8 ?_ factorRow123Cols072
  refine factorColumnsStep 64 8 ?_ factorRow123Cols064
  refine factorColumnsStep 56 8 ?_ factorRow123Cols056
  refine factorColumnsStep 48 8 ?_ factorRow123Cols048
  refine factorColumnsStep 40 8 ?_ factorRow123Cols040
  refine factorColumnsStep 32 8 ?_ factorRow123Cols032
  refine factorColumnsStep 24 8 ?_ factorRow123Cols024
  refine factorColumnsStep 16 8 ?_ factorRow123Cols016
  refine factorColumnsStep 8 8 ?_ factorRow123Cols008
  refine factorColumnsStep 0 8 ?_ factorRow123Cols000
  exact factorColumnsEmpty 123

private theorem factorRow124Cols000 : FactorBlock 124 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols008 : FactorBlock 124 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols016 : FactorBlock 124 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols024 : FactorBlock 124 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols032 : FactorBlock 124 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols040 : FactorBlock 124 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols048 : FactorBlock 124 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols056 : FactorBlock 124 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols064 : FactorBlock 124 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols072 : FactorBlock 124 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols080 : FactorBlock 124 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols088 : FactorBlock 124 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols096 : FactorBlock 124 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols104 : FactorBlock 124 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols112 : FactorBlock 124 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols120 : FactorBlock 124 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols128 : FactorBlock 124 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124Cols136 : FactorBlock 124 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow124 : FactorRow 124 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow124Cols136
  refine factorColumnsStep 128 8 ?_ factorRow124Cols128
  refine factorColumnsStep 120 8 ?_ factorRow124Cols120
  refine factorColumnsStep 112 8 ?_ factorRow124Cols112
  refine factorColumnsStep 104 8 ?_ factorRow124Cols104
  refine factorColumnsStep 96 8 ?_ factorRow124Cols096
  refine factorColumnsStep 88 8 ?_ factorRow124Cols088
  refine factorColumnsStep 80 8 ?_ factorRow124Cols080
  refine factorColumnsStep 72 8 ?_ factorRow124Cols072
  refine factorColumnsStep 64 8 ?_ factorRow124Cols064
  refine factorColumnsStep 56 8 ?_ factorRow124Cols056
  refine factorColumnsStep 48 8 ?_ factorRow124Cols048
  refine factorColumnsStep 40 8 ?_ factorRow124Cols040
  refine factorColumnsStep 32 8 ?_ factorRow124Cols032
  refine factorColumnsStep 24 8 ?_ factorRow124Cols024
  refine factorColumnsStep 16 8 ?_ factorRow124Cols016
  refine factorColumnsStep 8 8 ?_ factorRow124Cols008
  refine factorColumnsStep 0 8 ?_ factorRow124Cols000
  exact factorColumnsEmpty 124

private theorem factorRow125Cols000 : FactorBlock 125 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols008 : FactorBlock 125 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols016 : FactorBlock 125 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols024 : FactorBlock 125 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols032 : FactorBlock 125 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols040 : FactorBlock 125 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols048 : FactorBlock 125 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols056 : FactorBlock 125 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols064 : FactorBlock 125 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols072 : FactorBlock 125 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols080 : FactorBlock 125 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols088 : FactorBlock 125 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols096 : FactorBlock 125 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols104 : FactorBlock 125 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols112 : FactorBlock 125 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols120 : FactorBlock 125 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols128 : FactorBlock 125 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125Cols136 : FactorBlock 125 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow125 : FactorRow 125 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow125Cols136
  refine factorColumnsStep 128 8 ?_ factorRow125Cols128
  refine factorColumnsStep 120 8 ?_ factorRow125Cols120
  refine factorColumnsStep 112 8 ?_ factorRow125Cols112
  refine factorColumnsStep 104 8 ?_ factorRow125Cols104
  refine factorColumnsStep 96 8 ?_ factorRow125Cols096
  refine factorColumnsStep 88 8 ?_ factorRow125Cols088
  refine factorColumnsStep 80 8 ?_ factorRow125Cols080
  refine factorColumnsStep 72 8 ?_ factorRow125Cols072
  refine factorColumnsStep 64 8 ?_ factorRow125Cols064
  refine factorColumnsStep 56 8 ?_ factorRow125Cols056
  refine factorColumnsStep 48 8 ?_ factorRow125Cols048
  refine factorColumnsStep 40 8 ?_ factorRow125Cols040
  refine factorColumnsStep 32 8 ?_ factorRow125Cols032
  refine factorColumnsStep 24 8 ?_ factorRow125Cols024
  refine factorColumnsStep 16 8 ?_ factorRow125Cols016
  refine factorColumnsStep 8 8 ?_ factorRow125Cols008
  refine factorColumnsStep 0 8 ?_ factorRow125Cols000
  exact factorColumnsEmpty 125

private theorem factorRow126Cols000 : FactorBlock 126 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols008 : FactorBlock 126 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols016 : FactorBlock 126 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols024 : FactorBlock 126 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols032 : FactorBlock 126 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols040 : FactorBlock 126 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols048 : FactorBlock 126 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols056 : FactorBlock 126 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols064 : FactorBlock 126 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols072 : FactorBlock 126 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols080 : FactorBlock 126 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols088 : FactorBlock 126 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols096 : FactorBlock 126 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols104 : FactorBlock 126 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols112 : FactorBlock 126 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols120 : FactorBlock 126 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols128 : FactorBlock 126 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126Cols136 : FactorBlock 126 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow126 : FactorRow 126 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow126Cols136
  refine factorColumnsStep 128 8 ?_ factorRow126Cols128
  refine factorColumnsStep 120 8 ?_ factorRow126Cols120
  refine factorColumnsStep 112 8 ?_ factorRow126Cols112
  refine factorColumnsStep 104 8 ?_ factorRow126Cols104
  refine factorColumnsStep 96 8 ?_ factorRow126Cols096
  refine factorColumnsStep 88 8 ?_ factorRow126Cols088
  refine factorColumnsStep 80 8 ?_ factorRow126Cols080
  refine factorColumnsStep 72 8 ?_ factorRow126Cols072
  refine factorColumnsStep 64 8 ?_ factorRow126Cols064
  refine factorColumnsStep 56 8 ?_ factorRow126Cols056
  refine factorColumnsStep 48 8 ?_ factorRow126Cols048
  refine factorColumnsStep 40 8 ?_ factorRow126Cols040
  refine factorColumnsStep 32 8 ?_ factorRow126Cols032
  refine factorColumnsStep 24 8 ?_ factorRow126Cols024
  refine factorColumnsStep 16 8 ?_ factorRow126Cols016
  refine factorColumnsStep 8 8 ?_ factorRow126Cols008
  refine factorColumnsStep 0 8 ?_ factorRow126Cols000
  exact factorColumnsEmpty 126

private theorem factorRow127Cols000 : FactorBlock 127 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols008 : FactorBlock 127 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols016 : FactorBlock 127 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols024 : FactorBlock 127 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols032 : FactorBlock 127 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols040 : FactorBlock 127 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols048 : FactorBlock 127 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols056 : FactorBlock 127 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols064 : FactorBlock 127 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols072 : FactorBlock 127 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols080 : FactorBlock 127 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols088 : FactorBlock 127 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols096 : FactorBlock 127 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols104 : FactorBlock 127 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols112 : FactorBlock 127 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols120 : FactorBlock 127 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols128 : FactorBlock 127 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127Cols136 : FactorBlock 127 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow127 : FactorRow 127 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow127Cols136
  refine factorColumnsStep 128 8 ?_ factorRow127Cols128
  refine factorColumnsStep 120 8 ?_ factorRow127Cols120
  refine factorColumnsStep 112 8 ?_ factorRow127Cols112
  refine factorColumnsStep 104 8 ?_ factorRow127Cols104
  refine factorColumnsStep 96 8 ?_ factorRow127Cols096
  refine factorColumnsStep 88 8 ?_ factorRow127Cols088
  refine factorColumnsStep 80 8 ?_ factorRow127Cols080
  refine factorColumnsStep 72 8 ?_ factorRow127Cols072
  refine factorColumnsStep 64 8 ?_ factorRow127Cols064
  refine factorColumnsStep 56 8 ?_ factorRow127Cols056
  refine factorColumnsStep 48 8 ?_ factorRow127Cols048
  refine factorColumnsStep 40 8 ?_ factorRow127Cols040
  refine factorColumnsStep 32 8 ?_ factorRow127Cols032
  refine factorColumnsStep 24 8 ?_ factorRow127Cols024
  refine factorColumnsStep 16 8 ?_ factorRow127Cols016
  refine factorColumnsStep 8 8 ?_ factorRow127Cols008
  refine factorColumnsStep 0 8 ?_ factorRow127Cols000
  exact factorColumnsEmpty 127

private theorem factorRow128Cols000 : FactorBlock 128 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols008 : FactorBlock 128 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols016 : FactorBlock 128 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols024 : FactorBlock 128 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols032 : FactorBlock 128 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols040 : FactorBlock 128 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols048 : FactorBlock 128 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols056 : FactorBlock 128 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols064 : FactorBlock 128 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols072 : FactorBlock 128 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols080 : FactorBlock 128 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols088 : FactorBlock 128 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols096 : FactorBlock 128 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols104 : FactorBlock 128 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols112 : FactorBlock 128 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols120 : FactorBlock 128 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols128 : FactorBlock 128 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128Cols136 : FactorBlock 128 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow128 : FactorRow 128 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow128Cols136
  refine factorColumnsStep 128 8 ?_ factorRow128Cols128
  refine factorColumnsStep 120 8 ?_ factorRow128Cols120
  refine factorColumnsStep 112 8 ?_ factorRow128Cols112
  refine factorColumnsStep 104 8 ?_ factorRow128Cols104
  refine factorColumnsStep 96 8 ?_ factorRow128Cols096
  refine factorColumnsStep 88 8 ?_ factorRow128Cols088
  refine factorColumnsStep 80 8 ?_ factorRow128Cols080
  refine factorColumnsStep 72 8 ?_ factorRow128Cols072
  refine factorColumnsStep 64 8 ?_ factorRow128Cols064
  refine factorColumnsStep 56 8 ?_ factorRow128Cols056
  refine factorColumnsStep 48 8 ?_ factorRow128Cols048
  refine factorColumnsStep 40 8 ?_ factorRow128Cols040
  refine factorColumnsStep 32 8 ?_ factorRow128Cols032
  refine factorColumnsStep 24 8 ?_ factorRow128Cols024
  refine factorColumnsStep 16 8 ?_ factorRow128Cols016
  refine factorColumnsStep 8 8 ?_ factorRow128Cols008
  refine factorColumnsStep 0 8 ?_ factorRow128Cols000
  exact factorColumnsEmpty 128

private theorem factorRow129Cols000 : FactorBlock 129 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols008 : FactorBlock 129 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols016 : FactorBlock 129 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols024 : FactorBlock 129 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols032 : FactorBlock 129 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols040 : FactorBlock 129 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols048 : FactorBlock 129 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols056 : FactorBlock 129 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols064 : FactorBlock 129 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols072 : FactorBlock 129 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols080 : FactorBlock 129 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols088 : FactorBlock 129 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols096 : FactorBlock 129 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols104 : FactorBlock 129 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols112 : FactorBlock 129 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols120 : FactorBlock 129 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols128 : FactorBlock 129 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129Cols136 : FactorBlock 129 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow129 : FactorRow 129 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow129Cols136
  refine factorColumnsStep 128 8 ?_ factorRow129Cols128
  refine factorColumnsStep 120 8 ?_ factorRow129Cols120
  refine factorColumnsStep 112 8 ?_ factorRow129Cols112
  refine factorColumnsStep 104 8 ?_ factorRow129Cols104
  refine factorColumnsStep 96 8 ?_ factorRow129Cols096
  refine factorColumnsStep 88 8 ?_ factorRow129Cols088
  refine factorColumnsStep 80 8 ?_ factorRow129Cols080
  refine factorColumnsStep 72 8 ?_ factorRow129Cols072
  refine factorColumnsStep 64 8 ?_ factorRow129Cols064
  refine factorColumnsStep 56 8 ?_ factorRow129Cols056
  refine factorColumnsStep 48 8 ?_ factorRow129Cols048
  refine factorColumnsStep 40 8 ?_ factorRow129Cols040
  refine factorColumnsStep 32 8 ?_ factorRow129Cols032
  refine factorColumnsStep 24 8 ?_ factorRow129Cols024
  refine factorColumnsStep 16 8 ?_ factorRow129Cols016
  refine factorColumnsStep 8 8 ?_ factorRow129Cols008
  refine factorColumnsStep 0 8 ?_ factorRow129Cols000
  exact factorColumnsEmpty 129

private theorem factorRow130Cols000 : FactorBlock 130 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols008 : FactorBlock 130 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols016 : FactorBlock 130 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols024 : FactorBlock 130 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols032 : FactorBlock 130 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols040 : FactorBlock 130 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols048 : FactorBlock 130 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols056 : FactorBlock 130 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols064 : FactorBlock 130 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols072 : FactorBlock 130 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols080 : FactorBlock 130 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols088 : FactorBlock 130 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols096 : FactorBlock 130 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols104 : FactorBlock 130 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols112 : FactorBlock 130 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols120 : FactorBlock 130 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols128 : FactorBlock 130 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130Cols136 : FactorBlock 130 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow130 : FactorRow 130 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow130Cols136
  refine factorColumnsStep 128 8 ?_ factorRow130Cols128
  refine factorColumnsStep 120 8 ?_ factorRow130Cols120
  refine factorColumnsStep 112 8 ?_ factorRow130Cols112
  refine factorColumnsStep 104 8 ?_ factorRow130Cols104
  refine factorColumnsStep 96 8 ?_ factorRow130Cols096
  refine factorColumnsStep 88 8 ?_ factorRow130Cols088
  refine factorColumnsStep 80 8 ?_ factorRow130Cols080
  refine factorColumnsStep 72 8 ?_ factorRow130Cols072
  refine factorColumnsStep 64 8 ?_ factorRow130Cols064
  refine factorColumnsStep 56 8 ?_ factorRow130Cols056
  refine factorColumnsStep 48 8 ?_ factorRow130Cols048
  refine factorColumnsStep 40 8 ?_ factorRow130Cols040
  refine factorColumnsStep 32 8 ?_ factorRow130Cols032
  refine factorColumnsStep 24 8 ?_ factorRow130Cols024
  refine factorColumnsStep 16 8 ?_ factorRow130Cols016
  refine factorColumnsStep 8 8 ?_ factorRow130Cols008
  refine factorColumnsStep 0 8 ?_ factorRow130Cols000
  exact factorColumnsEmpty 130

private theorem factorRow131Cols000 : FactorBlock 131 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols008 : FactorBlock 131 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols016 : FactorBlock 131 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols024 : FactorBlock 131 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols032 : FactorBlock 131 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols040 : FactorBlock 131 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols048 : FactorBlock 131 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols056 : FactorBlock 131 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols064 : FactorBlock 131 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols072 : FactorBlock 131 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols080 : FactorBlock 131 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols088 : FactorBlock 131 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols096 : FactorBlock 131 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols104 : FactorBlock 131 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols112 : FactorBlock 131 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols120 : FactorBlock 131 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols128 : FactorBlock 131 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131Cols136 : FactorBlock 131 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow131 : FactorRow 131 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow131Cols136
  refine factorColumnsStep 128 8 ?_ factorRow131Cols128
  refine factorColumnsStep 120 8 ?_ factorRow131Cols120
  refine factorColumnsStep 112 8 ?_ factorRow131Cols112
  refine factorColumnsStep 104 8 ?_ factorRow131Cols104
  refine factorColumnsStep 96 8 ?_ factorRow131Cols096
  refine factorColumnsStep 88 8 ?_ factorRow131Cols088
  refine factorColumnsStep 80 8 ?_ factorRow131Cols080
  refine factorColumnsStep 72 8 ?_ factorRow131Cols072
  refine factorColumnsStep 64 8 ?_ factorRow131Cols064
  refine factorColumnsStep 56 8 ?_ factorRow131Cols056
  refine factorColumnsStep 48 8 ?_ factorRow131Cols048
  refine factorColumnsStep 40 8 ?_ factorRow131Cols040
  refine factorColumnsStep 32 8 ?_ factorRow131Cols032
  refine factorColumnsStep 24 8 ?_ factorRow131Cols024
  refine factorColumnsStep 16 8 ?_ factorRow131Cols016
  refine factorColumnsStep 8 8 ?_ factorRow131Cols008
  refine factorColumnsStep 0 8 ?_ factorRow131Cols000
  exact factorColumnsEmpty 131

private theorem factorRow132Cols000 : FactorBlock 132 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols008 : FactorBlock 132 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols016 : FactorBlock 132 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols024 : FactorBlock 132 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols032 : FactorBlock 132 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols040 : FactorBlock 132 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols048 : FactorBlock 132 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols056 : FactorBlock 132 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols064 : FactorBlock 132 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols072 : FactorBlock 132 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols080 : FactorBlock 132 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols088 : FactorBlock 132 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols096 : FactorBlock 132 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols104 : FactorBlock 132 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols112 : FactorBlock 132 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols120 : FactorBlock 132 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols128 : FactorBlock 132 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132Cols136 : FactorBlock 132 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow132 : FactorRow 132 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow132Cols136
  refine factorColumnsStep 128 8 ?_ factorRow132Cols128
  refine factorColumnsStep 120 8 ?_ factorRow132Cols120
  refine factorColumnsStep 112 8 ?_ factorRow132Cols112
  refine factorColumnsStep 104 8 ?_ factorRow132Cols104
  refine factorColumnsStep 96 8 ?_ factorRow132Cols096
  refine factorColumnsStep 88 8 ?_ factorRow132Cols088
  refine factorColumnsStep 80 8 ?_ factorRow132Cols080
  refine factorColumnsStep 72 8 ?_ factorRow132Cols072
  refine factorColumnsStep 64 8 ?_ factorRow132Cols064
  refine factorColumnsStep 56 8 ?_ factorRow132Cols056
  refine factorColumnsStep 48 8 ?_ factorRow132Cols048
  refine factorColumnsStep 40 8 ?_ factorRow132Cols040
  refine factorColumnsStep 32 8 ?_ factorRow132Cols032
  refine factorColumnsStep 24 8 ?_ factorRow132Cols024
  refine factorColumnsStep 16 8 ?_ factorRow132Cols016
  refine factorColumnsStep 8 8 ?_ factorRow132Cols008
  refine factorColumnsStep 0 8 ?_ factorRow132Cols000
  exact factorColumnsEmpty 132

private theorem factorRow133Cols000 : FactorBlock 133 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols008 : FactorBlock 133 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols016 : FactorBlock 133 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols024 : FactorBlock 133 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols032 : FactorBlock 133 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols040 : FactorBlock 133 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols048 : FactorBlock 133 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols056 : FactorBlock 133 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols064 : FactorBlock 133 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols072 : FactorBlock 133 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols080 : FactorBlock 133 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols088 : FactorBlock 133 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols096 : FactorBlock 133 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols104 : FactorBlock 133 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols112 : FactorBlock 133 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols120 : FactorBlock 133 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols128 : FactorBlock 133 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133Cols136 : FactorBlock 133 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow133 : FactorRow 133 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow133Cols136
  refine factorColumnsStep 128 8 ?_ factorRow133Cols128
  refine factorColumnsStep 120 8 ?_ factorRow133Cols120
  refine factorColumnsStep 112 8 ?_ factorRow133Cols112
  refine factorColumnsStep 104 8 ?_ factorRow133Cols104
  refine factorColumnsStep 96 8 ?_ factorRow133Cols096
  refine factorColumnsStep 88 8 ?_ factorRow133Cols088
  refine factorColumnsStep 80 8 ?_ factorRow133Cols080
  refine factorColumnsStep 72 8 ?_ factorRow133Cols072
  refine factorColumnsStep 64 8 ?_ factorRow133Cols064
  refine factorColumnsStep 56 8 ?_ factorRow133Cols056
  refine factorColumnsStep 48 8 ?_ factorRow133Cols048
  refine factorColumnsStep 40 8 ?_ factorRow133Cols040
  refine factorColumnsStep 32 8 ?_ factorRow133Cols032
  refine factorColumnsStep 24 8 ?_ factorRow133Cols024
  refine factorColumnsStep 16 8 ?_ factorRow133Cols016
  refine factorColumnsStep 8 8 ?_ factorRow133Cols008
  refine factorColumnsStep 0 8 ?_ factorRow133Cols000
  exact factorColumnsEmpty 133

private theorem factorRow134Cols000 : FactorBlock 134 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols008 : FactorBlock 134 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols016 : FactorBlock 134 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols024 : FactorBlock 134 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols032 : FactorBlock 134 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols040 : FactorBlock 134 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols048 : FactorBlock 134 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols056 : FactorBlock 134 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols064 : FactorBlock 134 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols072 : FactorBlock 134 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols080 : FactorBlock 134 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols088 : FactorBlock 134 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols096 : FactorBlock 134 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols104 : FactorBlock 134 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols112 : FactorBlock 134 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols120 : FactorBlock 134 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols128 : FactorBlock 134 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134Cols136 : FactorBlock 134 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow134 : FactorRow 134 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow134Cols136
  refine factorColumnsStep 128 8 ?_ factorRow134Cols128
  refine factorColumnsStep 120 8 ?_ factorRow134Cols120
  refine factorColumnsStep 112 8 ?_ factorRow134Cols112
  refine factorColumnsStep 104 8 ?_ factorRow134Cols104
  refine factorColumnsStep 96 8 ?_ factorRow134Cols096
  refine factorColumnsStep 88 8 ?_ factorRow134Cols088
  refine factorColumnsStep 80 8 ?_ factorRow134Cols080
  refine factorColumnsStep 72 8 ?_ factorRow134Cols072
  refine factorColumnsStep 64 8 ?_ factorRow134Cols064
  refine factorColumnsStep 56 8 ?_ factorRow134Cols056
  refine factorColumnsStep 48 8 ?_ factorRow134Cols048
  refine factorColumnsStep 40 8 ?_ factorRow134Cols040
  refine factorColumnsStep 32 8 ?_ factorRow134Cols032
  refine factorColumnsStep 24 8 ?_ factorRow134Cols024
  refine factorColumnsStep 16 8 ?_ factorRow134Cols016
  refine factorColumnsStep 8 8 ?_ factorRow134Cols008
  refine factorColumnsStep 0 8 ?_ factorRow134Cols000
  exact factorColumnsEmpty 134

private theorem factorRow135Cols000 : FactorBlock 135 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols008 : FactorBlock 135 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols016 : FactorBlock 135 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols024 : FactorBlock 135 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols032 : FactorBlock 135 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols040 : FactorBlock 135 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols048 : FactorBlock 135 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols056 : FactorBlock 135 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols064 : FactorBlock 135 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols072 : FactorBlock 135 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols080 : FactorBlock 135 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols088 : FactorBlock 135 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols096 : FactorBlock 135 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols104 : FactorBlock 135 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols112 : FactorBlock 135 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols120 : FactorBlock 135 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols128 : FactorBlock 135 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135Cols136 : FactorBlock 135 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow135 : FactorRow 135 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow135Cols136
  refine factorColumnsStep 128 8 ?_ factorRow135Cols128
  refine factorColumnsStep 120 8 ?_ factorRow135Cols120
  refine factorColumnsStep 112 8 ?_ factorRow135Cols112
  refine factorColumnsStep 104 8 ?_ factorRow135Cols104
  refine factorColumnsStep 96 8 ?_ factorRow135Cols096
  refine factorColumnsStep 88 8 ?_ factorRow135Cols088
  refine factorColumnsStep 80 8 ?_ factorRow135Cols080
  refine factorColumnsStep 72 8 ?_ factorRow135Cols072
  refine factorColumnsStep 64 8 ?_ factorRow135Cols064
  refine factorColumnsStep 56 8 ?_ factorRow135Cols056
  refine factorColumnsStep 48 8 ?_ factorRow135Cols048
  refine factorColumnsStep 40 8 ?_ factorRow135Cols040
  refine factorColumnsStep 32 8 ?_ factorRow135Cols032
  refine factorColumnsStep 24 8 ?_ factorRow135Cols024
  refine factorColumnsStep 16 8 ?_ factorRow135Cols016
  refine factorColumnsStep 8 8 ?_ factorRow135Cols008
  refine factorColumnsStep 0 8 ?_ factorRow135Cols000
  exact factorColumnsEmpty 135

private theorem factorRow136Cols000 : FactorBlock 136 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols008 : FactorBlock 136 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols016 : FactorBlock 136 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols024 : FactorBlock 136 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols032 : FactorBlock 136 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols040 : FactorBlock 136 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols048 : FactorBlock 136 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols056 : FactorBlock 136 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols064 : FactorBlock 136 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols072 : FactorBlock 136 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols080 : FactorBlock 136 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols088 : FactorBlock 136 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols096 : FactorBlock 136 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols104 : FactorBlock 136 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols112 : FactorBlock 136 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols120 : FactorBlock 136 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols128 : FactorBlock 136 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136Cols136 : FactorBlock 136 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow136 : FactorRow 136 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow136Cols136
  refine factorColumnsStep 128 8 ?_ factorRow136Cols128
  refine factorColumnsStep 120 8 ?_ factorRow136Cols120
  refine factorColumnsStep 112 8 ?_ factorRow136Cols112
  refine factorColumnsStep 104 8 ?_ factorRow136Cols104
  refine factorColumnsStep 96 8 ?_ factorRow136Cols096
  refine factorColumnsStep 88 8 ?_ factorRow136Cols088
  refine factorColumnsStep 80 8 ?_ factorRow136Cols080
  refine factorColumnsStep 72 8 ?_ factorRow136Cols072
  refine factorColumnsStep 64 8 ?_ factorRow136Cols064
  refine factorColumnsStep 56 8 ?_ factorRow136Cols056
  refine factorColumnsStep 48 8 ?_ factorRow136Cols048
  refine factorColumnsStep 40 8 ?_ factorRow136Cols040
  refine factorColumnsStep 32 8 ?_ factorRow136Cols032
  refine factorColumnsStep 24 8 ?_ factorRow136Cols024
  refine factorColumnsStep 16 8 ?_ factorRow136Cols016
  refine factorColumnsStep 8 8 ?_ factorRow136Cols008
  refine factorColumnsStep 0 8 ?_ factorRow136Cols000
  exact factorColumnsEmpty 136

private theorem factorRow137Cols000 : FactorBlock 137 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols008 : FactorBlock 137 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols016 : FactorBlock 137 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols024 : FactorBlock 137 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols032 : FactorBlock 137 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols040 : FactorBlock 137 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols048 : FactorBlock 137 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols056 : FactorBlock 137 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols064 : FactorBlock 137 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols072 : FactorBlock 137 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols080 : FactorBlock 137 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols088 : FactorBlock 137 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols096 : FactorBlock 137 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols104 : FactorBlock 137 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols112 : FactorBlock 137 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols120 : FactorBlock 137 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols128 : FactorBlock 137 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137Cols136 : FactorBlock 137 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow137 : FactorRow 137 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow137Cols136
  refine factorColumnsStep 128 8 ?_ factorRow137Cols128
  refine factorColumnsStep 120 8 ?_ factorRow137Cols120
  refine factorColumnsStep 112 8 ?_ factorRow137Cols112
  refine factorColumnsStep 104 8 ?_ factorRow137Cols104
  refine factorColumnsStep 96 8 ?_ factorRow137Cols096
  refine factorColumnsStep 88 8 ?_ factorRow137Cols088
  refine factorColumnsStep 80 8 ?_ factorRow137Cols080
  refine factorColumnsStep 72 8 ?_ factorRow137Cols072
  refine factorColumnsStep 64 8 ?_ factorRow137Cols064
  refine factorColumnsStep 56 8 ?_ factorRow137Cols056
  refine factorColumnsStep 48 8 ?_ factorRow137Cols048
  refine factorColumnsStep 40 8 ?_ factorRow137Cols040
  refine factorColumnsStep 32 8 ?_ factorRow137Cols032
  refine factorColumnsStep 24 8 ?_ factorRow137Cols024
  refine factorColumnsStep 16 8 ?_ factorRow137Cols016
  refine factorColumnsStep 8 8 ?_ factorRow137Cols008
  refine factorColumnsStep 0 8 ?_ factorRow137Cols000
  exact factorColumnsEmpty 137

private theorem factorRow138Cols000 : FactorBlock 138 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols008 : FactorBlock 138 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols016 : FactorBlock 138 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols024 : FactorBlock 138 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols032 : FactorBlock 138 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols040 : FactorBlock 138 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols048 : FactorBlock 138 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols056 : FactorBlock 138 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols064 : FactorBlock 138 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols072 : FactorBlock 138 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols080 : FactorBlock 138 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols088 : FactorBlock 138 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols096 : FactorBlock 138 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols104 : FactorBlock 138 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols112 : FactorBlock 138 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols120 : FactorBlock 138 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols128 : FactorBlock 138 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138Cols136 : FactorBlock 138 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow138 : FactorRow 138 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow138Cols136
  refine factorColumnsStep 128 8 ?_ factorRow138Cols128
  refine factorColumnsStep 120 8 ?_ factorRow138Cols120
  refine factorColumnsStep 112 8 ?_ factorRow138Cols112
  refine factorColumnsStep 104 8 ?_ factorRow138Cols104
  refine factorColumnsStep 96 8 ?_ factorRow138Cols096
  refine factorColumnsStep 88 8 ?_ factorRow138Cols088
  refine factorColumnsStep 80 8 ?_ factorRow138Cols080
  refine factorColumnsStep 72 8 ?_ factorRow138Cols072
  refine factorColumnsStep 64 8 ?_ factorRow138Cols064
  refine factorColumnsStep 56 8 ?_ factorRow138Cols056
  refine factorColumnsStep 48 8 ?_ factorRow138Cols048
  refine factorColumnsStep 40 8 ?_ factorRow138Cols040
  refine factorColumnsStep 32 8 ?_ factorRow138Cols032
  refine factorColumnsStep 24 8 ?_ factorRow138Cols024
  refine factorColumnsStep 16 8 ?_ factorRow138Cols016
  refine factorColumnsStep 8 8 ?_ factorRow138Cols008
  refine factorColumnsStep 0 8 ?_ factorRow138Cols000
  exact factorColumnsEmpty 138

private theorem factorRow139Cols000 : FactorBlock 139 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols008 : FactorBlock 139 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols016 : FactorBlock 139 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols024 : FactorBlock 139 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols032 : FactorBlock 139 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols040 : FactorBlock 139 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols048 : FactorBlock 139 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols056 : FactorBlock 139 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols064 : FactorBlock 139 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols072 : FactorBlock 139 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols080 : FactorBlock 139 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols088 : FactorBlock 139 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols096 : FactorBlock 139 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols104 : FactorBlock 139 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols112 : FactorBlock 139 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols120 : FactorBlock 139 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols128 : FactorBlock 139 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139Cols136 : FactorBlock 139 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow139 : FactorRow 139 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow139Cols136
  refine factorColumnsStep 128 8 ?_ factorRow139Cols128
  refine factorColumnsStep 120 8 ?_ factorRow139Cols120
  refine factorColumnsStep 112 8 ?_ factorRow139Cols112
  refine factorColumnsStep 104 8 ?_ factorRow139Cols104
  refine factorColumnsStep 96 8 ?_ factorRow139Cols096
  refine factorColumnsStep 88 8 ?_ factorRow139Cols088
  refine factorColumnsStep 80 8 ?_ factorRow139Cols080
  refine factorColumnsStep 72 8 ?_ factorRow139Cols072
  refine factorColumnsStep 64 8 ?_ factorRow139Cols064
  refine factorColumnsStep 56 8 ?_ factorRow139Cols056
  refine factorColumnsStep 48 8 ?_ factorRow139Cols048
  refine factorColumnsStep 40 8 ?_ factorRow139Cols040
  refine factorColumnsStep 32 8 ?_ factorRow139Cols032
  refine factorColumnsStep 24 8 ?_ factorRow139Cols024
  refine factorColumnsStep 16 8 ?_ factorRow139Cols016
  refine factorColumnsStep 8 8 ?_ factorRow139Cols008
  refine factorColumnsStep 0 8 ?_ factorRow139Cols000
  exact factorColumnsEmpty 139

private theorem factorRow140Cols000 : FactorBlock 140 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols008 : FactorBlock 140 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols016 : FactorBlock 140 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols024 : FactorBlock 140 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols032 : FactorBlock 140 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols040 : FactorBlock 140 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols048 : FactorBlock 140 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols056 : FactorBlock 140 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols064 : FactorBlock 140 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols072 : FactorBlock 140 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols080 : FactorBlock 140 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols088 : FactorBlock 140 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols096 : FactorBlock 140 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols104 : FactorBlock 140 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols112 : FactorBlock 140 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols120 : FactorBlock 140 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols128 : FactorBlock 140 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140Cols136 : FactorBlock 140 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow140 : FactorRow 140 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow140Cols136
  refine factorColumnsStep 128 8 ?_ factorRow140Cols128
  refine factorColumnsStep 120 8 ?_ factorRow140Cols120
  refine factorColumnsStep 112 8 ?_ factorRow140Cols112
  refine factorColumnsStep 104 8 ?_ factorRow140Cols104
  refine factorColumnsStep 96 8 ?_ factorRow140Cols096
  refine factorColumnsStep 88 8 ?_ factorRow140Cols088
  refine factorColumnsStep 80 8 ?_ factorRow140Cols080
  refine factorColumnsStep 72 8 ?_ factorRow140Cols072
  refine factorColumnsStep 64 8 ?_ factorRow140Cols064
  refine factorColumnsStep 56 8 ?_ factorRow140Cols056
  refine factorColumnsStep 48 8 ?_ factorRow140Cols048
  refine factorColumnsStep 40 8 ?_ factorRow140Cols040
  refine factorColumnsStep 32 8 ?_ factorRow140Cols032
  refine factorColumnsStep 24 8 ?_ factorRow140Cols024
  refine factorColumnsStep 16 8 ?_ factorRow140Cols016
  refine factorColumnsStep 8 8 ?_ factorRow140Cols008
  refine factorColumnsStep 0 8 ?_ factorRow140Cols000
  exact factorColumnsEmpty 140

private theorem factorRow141Cols000 : FactorBlock 141 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols008 : FactorBlock 141 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols016 : FactorBlock 141 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols024 : FactorBlock 141 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols032 : FactorBlock 141 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols040 : FactorBlock 141 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols048 : FactorBlock 141 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols056 : FactorBlock 141 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols064 : FactorBlock 141 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols072 : FactorBlock 141 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols080 : FactorBlock 141 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols088 : FactorBlock 141 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols096 : FactorBlock 141 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols104 : FactorBlock 141 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols112 : FactorBlock 141 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols120 : FactorBlock 141 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols128 : FactorBlock 141 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141Cols136 : FactorBlock 141 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow141 : FactorRow 141 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow141Cols136
  refine factorColumnsStep 128 8 ?_ factorRow141Cols128
  refine factorColumnsStep 120 8 ?_ factorRow141Cols120
  refine factorColumnsStep 112 8 ?_ factorRow141Cols112
  refine factorColumnsStep 104 8 ?_ factorRow141Cols104
  refine factorColumnsStep 96 8 ?_ factorRow141Cols096
  refine factorColumnsStep 88 8 ?_ factorRow141Cols088
  refine factorColumnsStep 80 8 ?_ factorRow141Cols080
  refine factorColumnsStep 72 8 ?_ factorRow141Cols072
  refine factorColumnsStep 64 8 ?_ factorRow141Cols064
  refine factorColumnsStep 56 8 ?_ factorRow141Cols056
  refine factorColumnsStep 48 8 ?_ factorRow141Cols048
  refine factorColumnsStep 40 8 ?_ factorRow141Cols040
  refine factorColumnsStep 32 8 ?_ factorRow141Cols032
  refine factorColumnsStep 24 8 ?_ factorRow141Cols024
  refine factorColumnsStep 16 8 ?_ factorRow141Cols016
  refine factorColumnsStep 8 8 ?_ factorRow141Cols008
  refine factorColumnsStep 0 8 ?_ factorRow141Cols000
  exact factorColumnsEmpty 141

private theorem factorRow142Cols000 : FactorBlock 142 0 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols008 : FactorBlock 142 8 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols016 : FactorBlock 142 16 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols024 : FactorBlock 142 24 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols032 : FactorBlock 142 32 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols040 : FactorBlock 142 40 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols048 : FactorBlock 142 48 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols056 : FactorBlock 142 56 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols064 : FactorBlock 142 64 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols072 : FactorBlock 142 72 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols080 : FactorBlock 142 80 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols088 : FactorBlock 142 88 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols096 : FactorBlock 142 96 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols104 : FactorBlock 142 104 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols112 : FactorBlock 142 112 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols120 : FactorBlock 142 120 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols128 : FactorBlock 142 128 8 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142Cols136 : FactorBlock 142 136 7 := by
  unfold FactorBlock
  decide +kernel

private theorem factorRow142 : FactorRow 142 := by
  refine factorRowFromColumns (by decide +kernel) ?_
  refine factorColumnsStep 136 7 ?_ factorRow142Cols136
  refine factorColumnsStep 128 8 ?_ factorRow142Cols128
  refine factorColumnsStep 120 8 ?_ factorRow142Cols120
  refine factorColumnsStep 112 8 ?_ factorRow142Cols112
  refine factorColumnsStep 104 8 ?_ factorRow142Cols104
  refine factorColumnsStep 96 8 ?_ factorRow142Cols096
  refine factorColumnsStep 88 8 ?_ factorRow142Cols088
  refine factorColumnsStep 80 8 ?_ factorRow142Cols080
  refine factorColumnsStep 72 8 ?_ factorRow142Cols072
  refine factorColumnsStep 64 8 ?_ factorRow142Cols064
  refine factorColumnsStep 56 8 ?_ factorRow142Cols056
  refine factorColumnsStep 48 8 ?_ factorRow142Cols048
  refine factorColumnsStep 40 8 ?_ factorRow142Cols040
  refine factorColumnsStep 32 8 ?_ factorRow142Cols032
  refine factorColumnsStep 24 8 ?_ factorRow142Cols024
  refine factorColumnsStep 16 8 ?_ factorRow142Cols016
  refine factorColumnsStep 8 8 ?_ factorRow142Cols008
  refine factorColumnsStep 0 8 ?_ factorRow142Cols000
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
