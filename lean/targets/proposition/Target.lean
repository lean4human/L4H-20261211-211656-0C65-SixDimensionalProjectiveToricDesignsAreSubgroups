import Mathlib

def wishpool_target_prop : Prop :=
  ¬ ∃ X : Finset (Fin 6 → Real.Angle),
    X.card = 36 ∧
    (∀ φ ∈ X, φ 0 = 0) ∧
    (∀ a b c d : Fin 6,
      Finset.sum X (fun φ =>
        (Real.Angle.toCircle (φ a + φ b - φ c - φ d) : ℂ)) =
        (if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 36 else 0)) ∧
    (¬ ∃ H : AddSubgroup (Fin 6 → Real.Angle),
      (H : Set (Fin 6 → Real.Angle)) = (X : Set (Fin 6 → Real.Angle)))
