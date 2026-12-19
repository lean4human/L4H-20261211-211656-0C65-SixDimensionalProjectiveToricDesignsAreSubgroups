import Mathlib
import Target

private def sidon6 : Fin 6 → ℤ := ![0, 1, 3, 8, 23, 27]

private lemma sidon6_not_dvd :
    ∀ a b c d : Fin 6,
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
        ¬ ((36 : ℤ) ∣ (sidon6 a + sidon6 b - sidon6 c - sidon6 d)) := by
  decide

private noncomputable def stepAngle (m : ℤ) : Real.Angle :=
  (((m : ℝ) * (2 * Real.pi / 36) : ℝ) : Real.Angle)

private noncomputable def shift6 (i : Fin 6) : Real.Angle :=
  if i = 1 then ((Real.pi / 36 : ℝ) : Real.Angle) else 0

private noncomputable def point36 (k : Fin 36) (i : Fin 6) : Real.Angle :=
  (k : ℕ) • stepAngle (sidon6 i) + shift6 i

private lemma stepAngle_eq_zero_iff (m : ℤ) :
    stepAngle m = 0 ↔ (36 : ℤ) ∣ m := by
  rw [stepAngle, Real.Angle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have hreal : (m : ℝ) = ((36 * n : ℤ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hreal
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring

private lemma point36_injective : Function.Injective point36 := by
  intro j k hjk
  have h1 : point36 j 1 = point36 k 1 := congrFun hjk 1
  simp only [point36, sidon6, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have h1' : (j : ℕ) • stepAngle 1 = (k : ℕ) • stepAngle 1 := add_right_cancel h1
  have hsub : ((j : ℤ) - (k : ℤ)) • stepAngle 1 = 0 := by
    rw [sub_zsmul, natCast_zsmul, natCast_zsmul, h1', add_neg_cancel]
  have hstep : ((j : ℤ) - (k : ℤ)) • stepAngle 1 = stepAngle ((j : ℤ) - (k : ℤ)) := by
    simp only [stepAngle, ← Real.Angle.coe_zsmul, zsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hstep, stepAngle_eq_zero_iff] at hsub
  rcases hsub with ⟨n, hn⟩
  have hj : (j : ℤ) < 36 := by exact_mod_cast j.isLt
  have hk : (k : ℤ) < 36 := by exact_mod_cast k.isLt
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg _
  have hn0 : n = 0 := by omega
  have hjk' : (j : ℕ) = (k : ℕ) := by omega
  exact Fin.ext hjk'

private lemma zero_not_mem_map_point36 :
    (0 : Fin 6 → Real.Angle) ∉ Finset.univ.map ⟨point36, point36_injective⟩ := by
  intro hmem
  rcases Finset.mem_map.mp hmem with ⟨k, _, hk⟩
  have h1 : point36 k 1 = 0 := congrFun hk 1
  simp only [point36, sidon6, shift6, ite_true, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have hcoe : (k : ℕ) • stepAngle 1 + ((Real.pi / 36 : ℝ) : Real.Angle) =
      ((((2 * (k : ℕ) + 1 : ℤ) : ℝ) * (Real.pi / 36) : ℝ) : Real.Angle) := by
    simp only [stepAngle, ← Real.Angle.coe_nsmul, ← Real.Angle.coe_add, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hcoe, Real.Angle.coe_eq_zero_iff] at h1
  rcases h1 with ⟨n, hn⟩
  rw [zsmul_eq_mul] at hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hreal : ((2 * (k : ℕ) + 1 : ℤ) : ℝ) = ((72 * n : ℤ) : ℝ) := by
    push_cast
    push_cast at hn
    nlinarith
  have hint : (2 * (k : ℕ) + 1 : ℤ) = 72 * n := by exact_mod_cast hreal
  omega

private lemma stepAngle_add (m n : ℤ) : stepAngle (m + n) = stepAngle m + stepAngle n := by
  simp only [stepAngle, ← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

private lemma stepAngle_sub (m n : ℤ) : stepAngle (m - n) = stepAngle m - stepAngle n := by
  simp only [stepAngle, ← Real.Angle.coe_sub]
  congr 1
  push_cast
  ring

private lemma toCircle_nsmul_val (n : ℕ) (θ : Real.Angle) :
    (Real.Angle.toCircle (n • θ) : ℂ) = (Real.Angle.toCircle θ : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Real.Angle.toCircle_add]
    change (Real.Angle.toCircle (n • θ) : ℂ) * (Real.Angle.toCircle θ : ℂ) = _
    rw [ih, pow_succ]

private lemma sum_geom_stepAngle (m : ℤ) (hm : ¬ ((36 : ℤ) ∣ m)) :
    Finset.sum (Finset.univ : Finset (Fin 36))
      (fun k => (Real.Angle.toCircle ((k : ℕ) • stepAngle m) : ℂ)) = 0 := by
  set z : ℂ := (Real.Angle.toCircle (stepAngle m) : ℂ)
  have hterm : ∀ k : Fin 36,
      (Real.Angle.toCircle ((k : ℕ) • stepAngle m) : ℂ) = z ^ (k : ℕ) :=
    fun k => toCircle_nsmul_val k (stepAngle m)
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n) 36]
  have hz_ne : z ≠ 1 := by
    intro hz
    have hexp : Complex.exp ((((m : ℝ) * (2 * Real.pi / 36) : ℝ) : ℂ) * Complex.I) = 1 := by
      have hz' : (Real.Angle.toCircle (stepAngle m) : ℂ) = 1 := hz
      rw [stepAngle, Real.Angle.toCircle_coe] at hz'
      exact hz'
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨n, hn⟩
    have hmul : (((m : ℝ) * (2 * Real.pi / 36) : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      have h1 : (((m : ℝ) * (2 * Real.pi / 36) : ℝ) : ℂ) * Complex.I =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc] using hn
      exact mul_right_cancel₀ Complex.I_ne_zero h1
    have hreal : (m : ℝ) * (2 * Real.pi / 36) = (n : ℝ) * (2 * Real.pi) := by
      exact_mod_cast hmul
    have h0 : stepAngle m = 0 := by
      rw [stepAngle, Real.Angle.coe_eq_zero_iff]
      exact ⟨n, by rw [zsmul_eq_mul]; exact hreal.symm⟩
    exact hm ((stepAngle_eq_zero_iff m).mp h0)
  have hz36 : z ^ 36 = 1 := by
    rw [← toCircle_nsmul_val 36 (stepAngle m)]
    have h36 : (36 : ℕ) • stepAngle m = stepAngle (36 * m) := by
      simp only [stepAngle, ← Real.Angle.coe_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [h36, (stepAngle_eq_zero_iff (36 * m)).mpr ⟨m, rfl⟩, Real.Angle.toCircle_zero]
    rfl
  have hgeom := geom_sum_mul z 36
  rw [hz36, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rw [wishpool_target_prop, not_not]
  refine ⟨Finset.univ.map ⟨point36, point36_injective⟩, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro φ hφ
    rcases Finset.mem_map.mp hφ with ⟨k, _, rfl⟩
    simp [point36, sidon6, stepAngle, shift6]
  · intro a b c d
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    split_ifs with hcond
    · have hzero : ∀ k : Fin 36,
          point36 k a + point36 k b - point36 k c - point36 k d = 0 := by
        intro k
        rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> abel
      simp [hzero]
    · set m : ℤ := sidon6 a + sidon6 b - sidon6 c - sidon6 d
      set v : Real.Angle := shift6 a + shift6 b - shift6 c - shift6 d
      have hdecomp : ∀ k : Fin 36,
          point36 k a + point36 k b - point36 k c - point36 k d =
            v + (k : ℕ) • stepAngle m := by
        intro k
        simp only [point36, m, v]
        rw [stepAngle_sub, stepAngle_sub, stepAngle_add,
          smul_sub, smul_sub, smul_add]
        abel
      have hfactor : ∀ k : Fin 36,
          (Real.Angle.toCircle (point36 k a + point36 k b - point36 k c - point36 k d) : ℂ) =
            (Real.Angle.toCircle v : ℂ) *
              (Real.Angle.toCircle ((k : ℕ) • stepAngle m) : ℂ) := by
        intro k
        rw [hdecomp k, Real.Angle.toCircle_add]
        rfl
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [sum_geom_stepAngle m (sidon6_not_dvd a b c d hcond), mul_zero]
  · rintro ⟨H, hH⟩
    have h0 : (0 : Fin 6 → Real.Angle) ∈ (H : Set (Fin 6 → Real.Angle)) := H.zero_mem
    rw [hH] at h0
    exact zero_not_mem_map_point36 h0
