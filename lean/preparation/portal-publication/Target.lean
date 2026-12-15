import Mathlib

def isolatedHadamardIsDephased {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  (∀ i j, Complex.normSq (H i j) = 1) ∧
  (∀ i j,
    Finset.univ.sum (fun k : Fin (n + 1) => H i k * star (H j k)) =
      (if i = j then (n : ℂ) + 1 else 0)) ∧
  (∀ j, H 0 j = 1) ∧
  (∀ i, H i 0 = 1)

def isolatedHadamardHasPositiveDefect {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ R : Fin (n + 1) → Fin (n + 1) → ℝ,
    (∃ i j, R i j ≠ 0) ∧
    (∀ j, R 0 j = 0) ∧
    (∀ i, R i 0 = 0) ∧
    ∀ i j, i < j →
      Finset.univ.sum (fun k : Fin (n + 1) =>
        H i k * star (H j k) * ((R i k : ℂ) - (R j k : ℂ))) = 0

def isolatedHadamardIsIsolated {n : ℕ}
    (H : Fin (n + 1) → Fin (n + 1) → ℂ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ K : Fin (n + 1) → Fin (n + 1) → ℂ,
      isolatedHadamardIsDephased K →
      (∀ i j, Complex.normSq (K i j - H i j) < ε) →
      K = H

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Fin (n + 1) → ℂ),
    isolatedHadamardIsDephased H ∧
    isolatedHadamardHasPositiveDefect H ∧
    isolatedHadamardIsIsolated H
