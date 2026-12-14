/-
# Momentos de operadores: log-convexidade e a cota pelo traço   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): as duas desigualdades
  de operadores de Lü–Wang–Wu (arXiv 2610.20242) §4.6, (4.64)–(4.65), sem teorema espectral:
  só Cauchy–Schwarz.

DEFINIÇÕES
  momento T f k = Re⟨f, (T T*)^k f⟩  (T operador linear contínuo num espaço com produto interno
                  complexo completo, T* o adjunto).

O QUE ESTÁ PROVADO
  * `razao_cresce`, `log_convexo`: se m_k ≥ 0 e m_{k+1}² ≤ m_k·m_{k+2}, então m_1^R ≤ m_0^{R−1}·m_R.
  * `momentos_log_convexos`: momento T f k ≥ 0 e momento_{k+1}² ≤ momento_k·momento_{k+2}.
  * `holder_adjunto` ((4.65)): ‖T* f‖² ≤ (‖f‖²)^{(R−1)/R} · (Re⟨f, (TT*)^R f⟩)^{1/R}  (R ≥ 1).
  * `cota_traco` ((4.64)): ‖D(Σ_i x_i u_i)‖² ≤ (Σ_i ‖D u_i‖²)·(Σ_i |x_i|²).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped InnerProductSpace

namespace H1Lichtman

/-! ## 1. Sequências log-convexas -/

theorem razao_cresce {m : ℕ → ℝ} (h0 : ∀ k, 0 ≤ m k)
    (hc : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2)) (h1 : 0 < m 1) :
    ∀ R : ℕ, m 1 * m R ≤ m 0 * m (R + 1) := by
  have hpos : ∀ k, 0 < m k ∧ 0 < m (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, h1⟩
      by_contra hm
      have hm0 : m 0 = 0 := le_antisymm (not_lt.mp hm) (h0 0)
      have := hc 0
      rw [hm0, zero_mul] at this
      nlinarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      by_contra hm
      have hm0 : m (k + 2) = 0 := le_antisymm (not_lt.mp hm) (h0 _)
      have := hc k
      rw [hm0, mul_zero] at this
      nlinarith [ih.2]
  intro R
  induction R with
  | zero => rw [mul_comm]
  | succ R ih =>
    have hR := hc R
    have hp := (hpos (R + 1)).1
    have hp0 := (hpos R).1
    nlinarith [mul_nonneg (sub_nonneg.mpr ih) (h0 (R + 2)),
      mul_nonneg (sub_nonneg.mpr hR) h1.le, mul_pos hp hp0]

theorem log_convexo {m : ℕ → ℝ} (h0 : ∀ k, 0 ≤ m k)
    (hc : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2)) :
    ∀ R : ℕ, 1 ≤ R → m 1 ^ R ≤ m 0 ^ (R - 1) * m R := by
  rcases (h0 1).eq_or_lt with h1 | h1
  · intro R hR
    rw [← h1, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg (h0 0) _) (h0 R)
  · have hrz := razao_cresce h0 hc h1
    intro R hR
    induction R with
    | zero => omega
    | succ R ih =>
      rcases Nat.eq_zero_or_pos R with hR0 | hR0
      · subst hR0; simp
      · have ih' := ih hR0
        have hstep := hrz R
        calc m 1 ^ (R + 1) = m 1 * m 1 ^ R := by ring
          _ ≤ m 1 * (m 0 ^ (R - 1) * m R) := mul_le_mul_of_nonneg_left ih' h1.le
          _ = m 0 ^ (R - 1) * (m 1 * m R) := by ring
          _ ≤ m 0 ^ (R - 1) * (m 0 * m (R + 1)) :=
              mul_le_mul_of_nonneg_left hstep (pow_nonneg (h0 0) _)
          _ = m 0 ^ (R + 1 - 1) * m (R + 1) := by
              rw [show R + 1 - 1 = (R - 1) + 1 by omega, pow_succ]; ring

/-! ## 2. Os momentos de T T* -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `Re⟨f, (T T*)^k f⟩`. -/
noncomputable def momento (T : E →L[ℂ] E) (f : E) (k : ℕ) : ℝ :=
  RCLike.re ⟪f, ((T ∘L ContinuousLinearMap.adjoint T) ^ k) f⟫_ℂ

theorem adjunto_auto (T : E →L[ℂ] E) :
    ContinuousLinearMap.adjoint (T ∘L ContinuousLinearMap.adjoint T) =
      T ∘L ContinuousLinearMap.adjoint T := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem adjunto_pot (T : E →L[ℂ] E) (k : ℕ) :
    ContinuousLinearMap.adjoint ((T ∘L ContinuousLinearMap.adjoint T) ^ k) =
      (T ∘L ContinuousLinearMap.adjoint T) ^ k := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
    adjunto_auto]

/-- `⟨f, C^{a+b} f⟩ = ⟨C^a f, C^b f⟩` para `C = T T*`. -/
theorem inner_pot_split (T : E →L[ℂ] E) (f : E) (a b : ℕ) :
    ⟪f, ((T ∘L ContinuousLinearMap.adjoint T) ^ (a + b)) f⟫_ℂ =
      ⟪((T ∘L ContinuousLinearMap.adjoint T) ^ a) f,
        ((T ∘L ContinuousLinearMap.adjoint T) ^ b) f⟫_ℂ := by
  rw [pow_add, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
    adjunto_pot]

/-- `⟨f, C^{a+1+b} f⟩ = ⟨T* C^a f, T* C^b f⟩`. -/
theorem inner_pot_split_adj (T : E →L[ℂ] E) (f : E) (a b : ℕ) :
    ⟪f, ((T ∘L ContinuousLinearMap.adjoint T) ^ (a + 1 + b)) f⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ a) f),
        ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ b) f)⟫_ℂ := by
  rw [inner_pot_split T f (a + 1) b, pow_succ', ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right T
      (ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ a) f))
      (((T ∘L ContinuousLinearMap.adjoint T) ^ b) f)]

theorem momento_par (T : E →L[ℂ] E) (f : E) (i : ℕ) :
    momento T f (i + i) = ‖((T ∘L ContinuousLinearMap.adjoint T) ^ i) f‖ ^ 2 := by
  unfold momento
  rw [inner_pot_split T f i i, inner_self_eq_norm_sq]

theorem momento_impar (T : E →L[ℂ] E) (f : E) (i : ℕ) :
    momento T f (i + 1 + i) =
      ‖ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ i) f)‖ ^ 2 := by
  unfold momento
  rw [inner_pot_split_adj T f i i, inner_self_eq_norm_sq]

theorem momento_nonneg (T : E →L[ℂ] E) (f : E) (k : ℕ) : 0 ≤ momento T f k := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [two_mul, momento_par]; exact sq_nonneg _
  · rw [show 2 * i + 1 = i + 1 + i by ring, momento_impar]; exact sq_nonneg _

theorem quad_le_of_le {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b * c) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 ≤ b ^ 2 * c ^ 2 := by
  have := pow_le_pow_left₀ ha h 2
  rw [mul_pow] at this
  exact this

/-- **Log-convexidade** dos momentos `Re⟨f, (TT*)^k f⟩`. -/
theorem momentos_log_convexos (T : E →L[ℂ] E) (f : E) (k : ℕ) :
    momento T f (k + 1) ^ 2 ≤ momento T f k * momento T f (k + 2) := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k
  · -- k = 2i
    have e1 : momento T f (2 * i + 1) =
        RCLike.re ⟪((T ∘L ContinuousLinearMap.adjoint T) ^ i) f,
          ((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f⟫_ℂ := by
      unfold momento; rw [show 2 * i + 1 = i + (i + 1) by ring, inner_pot_split]
    have hcs := re_inner_le_norm (𝕜 := ℂ) (((T ∘L ContinuousLinearMap.adjoint T) ^ i) f)
      (((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f)
    rw [← e1] at hcs
    have h0 : momento T f (2 * i) = ‖((T ∘L ContinuousLinearMap.adjoint T) ^ i) f‖ ^ 2 := by
      rw [two_mul, momento_par]
    have h2 : momento T f (2 * i + 2) =
        ‖((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f‖ ^ 2 := by
      rw [show 2 * i + 2 = (i + 1) + (i + 1) by ring, momento_par]
    rw [h0, h2]
    exact quad_le_of_le (momento_nonneg T f _) hcs (norm_nonneg _) (norm_nonneg _)
  · -- k = 2i + 1
    have e1 : momento T f (2 * i + 1 + 1) =
        RCLike.re ⟪ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ i) f),
          ContinuousLinearMap.adjoint T
            (((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f)⟫_ℂ := by
      unfold momento; rw [show 2 * i + 1 + 1 = i + 1 + (i + 1) by ring, inner_pot_split_adj]
    have hcs := re_inner_le_norm (𝕜 := ℂ)
      (ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ i) f))
      (ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f))
    rw [← e1] at hcs
    have h0 : momento T f (2 * i + 1) =
        ‖ContinuousLinearMap.adjoint T (((T ∘L ContinuousLinearMap.adjoint T) ^ i) f)‖ ^ 2 := by
      rw [show 2 * i + 1 = i + 1 + i by ring, momento_impar]
    have h2 : momento T f (2 * i + 1 + 2) = ‖ContinuousLinearMap.adjoint T
        (((T ∘L ContinuousLinearMap.adjoint T) ^ (i + 1)) f)‖ ^ 2 := by
      rw [show 2 * i + 1 + 2 = (i + 1) + 1 + (i + 1) by ring, momento_impar]
    rw [h0, h2]
    exact quad_le_of_le (momento_nonneg T f _) hcs (norm_nonneg _) (norm_nonneg _)

/-- **Hölder para os momentos** ((4.65) de LWW): `‖T* f‖² ≤ ‖f‖^{2(R−1)/R}·(Re⟨f,(TT*)^R f⟩)^{1/R}`. -/
theorem holder_adjunto (T : E →L[ℂ] E) (f : E) {R : ℕ} (hR : 1 ≤ R) :
    ‖ContinuousLinearMap.adjoint T f‖ ^ 2 ≤
      (‖f‖ ^ 2) ^ (((R : ℝ) - 1) / R) * (momento T f R) ^ ((1 : ℝ) / R) := by
  have hlc := log_convexo (momento_nonneg T f) (momentos_log_convexos T f) R hR
  have e0 : momento T f 0 = ‖f‖ ^ 2 := by
    have := momento_par T f 0
    simpa using this
  have e1 : momento T f 1 = ‖ContinuousLinearMap.adjoint T f‖ ^ 2 := by
    have := momento_impar T f 0
    simpa using this
  rw [← e0, ← e1]
  have hm0 := momento_nonneg T f 0
  have hm1 := momento_nonneg T f 1
  have hmR := momento_nonneg T f R
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  calc momento T f 1 = (momento T f 1 ^ R) ^ ((1 : ℝ) / R) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm1, mul_one_div_cancel hR0, Real.rpow_one]
    _ ≤ (momento T f 0 ^ (R - 1) * momento T f R) ^ ((1 : ℝ) / R) :=
        Real.rpow_le_rpow (pow_nonneg hm1 _) hlc (by positivity)
    _ = momento T f 0 ^ (((R : ℝ) - 1) / R) * momento T f R ^ ((1 : ℝ) / R) := by
        rw [Real.mul_rpow (pow_nonneg hm0 _) hmR, ← Real.rpow_natCast, ← Real.rpow_mul hm0]
        congr 2
        rw [Nat.cast_sub hR]
        push_cast
        ring

/-! ## 3. A cota pelo traço -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Cota pelo traço** ((4.64) de LWW): `‖D(Σ x_i u_i)‖² ≤ (Σ ‖D u_i‖²)(Σ |x_i|²)`. -/
theorem cota_traco {ι : Type*} (s : Finset ι) (D : E →L[ℂ] F) (u : ι → E) (x : ι → ℂ) :
    ‖D (∑ i ∈ s, x i • u i)‖ ^ 2 ≤ (∑ i ∈ s, ‖D (u i)‖ ^ 2) * (∑ i ∈ s, ‖x i‖ ^ 2) := by
  rw [map_sum]
  simp_rw [map_smul]
  have h1 : ‖∑ i ∈ s, x i • D (u i)‖ ≤ ∑ i ∈ s, ‖D (u i)‖ * ‖x i‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, mul_comm]))
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖D (u i)‖) (fun i => ‖x i‖)
  have h3 : ‖∑ i ∈ s, x i • D (u i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖D (u i)‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2) := h1.trans h2
  have hA := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ s) => sq_nonneg ‖D (u i)‖)
  have hB := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ s) => sq_nonneg ‖x i‖)
  calc ‖∑ i ∈ s, x i • D (u i)‖ ^ 2
      ≤ (Real.sqrt (∑ i ∈ s, ‖D (u i)‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖x i‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = (∑ i ∈ s, ‖D (u i)‖ ^ 2) * (∑ i ∈ s, ‖x i‖ ^ 2) := by rw [mul_pow, hA, hB]

end H1Lichtman

#print axioms H1Lichtman.log_convexo
#print axioms H1Lichtman.holder_adjunto
#print axioms H1Lichtman.cota_traco
