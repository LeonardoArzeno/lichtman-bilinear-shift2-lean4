/-
# A forma bilinear do determinante   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): a cota da forma
  bilinear Σ_{k,ℓ ∈ R} x(k)·y(ℓ)·e(ξ·det(k, ℓ)) numa caixa R = [−A, A] × [−B, B] de ℤ². Esta é a
  economia das arestas "limpas" de Lü–Wang–Wu (arXiv 2610.20242), (4.43)–(4.46).

DEFINIÇÕES
  intervaloZ A = [−A, A] ∩ ℤ (como Ico (−A) (A + 1)).
  detZ k ℓ     = k₁ℓ₂ − k₂ℓ₁.
  gramZ A B ξ  = Σ_{|j| ≤ 2B} B(2A + 1, ξj),  B(N, t) = min(N, 1/(2‖t‖)) (`Real.linearExpBound`).

O QUE ESTÁ PROVADO
  * `norm_soma_geo_le`: |Σ_{|h|≤A} e(βh)| ≤ B(2A + 1, β).
  * `gram_le`         : Σ_{|h|≤A} |Σ_{|k|≤B} u_k e(ξhk)|² ≤ gramZ A B ξ · Σ_k |u_k|².
  * `bilinear_det_le` : |Σ_{k,ℓ∈R} x(k)y(ℓ)e(ξ det(k, ℓ))| ≤ gramZ A B ξ · ‖x‖₂ · ‖y‖₂.
  * `gramZ_le`        : se |ξ − c/d| ≤ 1/d², mdc(c, d) = 1, d ≥ 1, então
                        gramZ A B ξ ≤ (2A + 1) + 2(2B/d + 1)(3(2A + 1) + d(1 + log d)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a soma geométrica e o lema de Vinogradov são teoremas do PaperLib
    (`CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound`,
    `PaperLib.Real.sum_Icc_linearExpBound_le`).
-/
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

/-! ## 1. Intervalos e a soma geométrica -/

/-- `[−A, A] ∩ ℤ`. -/
def intervaloZ (A : ℕ) : Finset ℤ := Finset.Ico (-(A : ℤ)) ((A : ℤ) + 1)

theorem mem_intervaloZ {A : ℕ} {h : ℤ} : h ∈ intervaloZ A ↔ -(A : ℤ) ≤ h ∧ h ≤ A := by
  unfold intervaloZ; rw [Finset.mem_Ico]; omega

theorem norm_soma_geo_le (A : ℕ) (β : ℝ) :
    ‖∑ h ∈ intervaloZ A, stdExp (β * h)‖ ≤ Real.linearExpBound (2 * A + 1) β := by
  have h := CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound
    (a := -(A : ℤ)) (b := (A : ℤ) + 1) (N := 2 * A + 1) (by push_cast; omega) β 0
  simpa [intervaloZ] using h

theorem linearExpBound_neg (N : ℕ) (t : ℝ) :
    Real.linearExpBound N (-t) = Real.linearExpBound N t := by
  rw [Real.linearExpBound_def, Real.linearExpBound_def]
  have e : ‖((-t : ℝ) : UnitAddCircle)‖ = ‖((t : ℝ) : UnitAddCircle)‖ := by
    rw [AddCircle.coe_neg, norm_neg]
  rw [e]

/-! ## 2. A soma de Gram -/

/-- `gramZ A B ξ = Σ_{|j| ≤ 2B} B(2A + 1, ξj)`. -/
noncomputable def gramZ (A B : ℕ) (ξ : ℝ) : ℝ :=
  ∑ j ∈ intervaloZ (2 * B), Real.linearExpBound (2 * A + 1) (ξ * j)

theorem gramZ_neg (A B : ℕ) (ξ : ℝ) : gramZ A B (-ξ) = gramZ A B ξ := by
  unfold gramZ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_mul, linearExpBound_neg]

theorem soma_desloc_le (A B : ℕ) (ξ : ℝ) {k : ℤ} (hk : k ∈ intervaloZ B) :
    ∑ k' ∈ intervaloZ B, Real.linearExpBound (2 * A + 1) (ξ * ((k - k' : ℤ) : ℝ))
      ≤ gramZ A B ξ := by
  unfold gramZ
  have hinj : ∀ a ∈ intervaloZ B, ∀ b ∈ intervaloZ B, k - a = k - b → a = b :=
    fun a _ b _ h => by linarith
  rw [← Finset.sum_image (f := fun j : ℤ => Real.linearExpBound (2 * A + 1) (ξ * (j : ℝ)))
    (g := fun k' : ℤ => k - k') hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
    (fun j _ _ => Real.linearExpBound_nonneg _ _)
  obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hj
  rw [mem_intervaloZ] at hk hk' ⊢
  push_cast
  omega

/-- `|Σ_k u_k e(ξhk)|²` aberto como soma dupla. -/
theorem quad_eq (B : ℕ) (ξ : ℝ) (u : ℤ → ℂ) (h : ℤ) :
    ((‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B,
        u k * star (u k') * stdExp (ξ * ((k - k' : ℤ) : ℝ) * h) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  have e : ξ * ((k - k' : ℤ) : ℝ) * h = ξ * h * k + -(ξ * h * k') := by push_cast; ring
  rw [e, stdExp_add, ← star_stdExp]
  simp only [map_mul, Complex.star_def]
  ring

theorem norm_quad_le (A B : ℕ) (ξ : ℝ) (u : ℤ → ℂ) :
    ∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 ≤
      ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, ‖u k‖ * ‖u k'‖ *
        Real.linearExpBound (2 * A + 1) (ξ * ((k - k' : ℤ) : ℝ)) := by
  have hc : ((∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, u k * star (u k') *
        ∑ h ∈ intervaloZ A, stdExp (ξ * ((k - k' : ℤ) : ℝ) * h) := by
    rw [Complex.ofReal_sum]
    simp_rw [quad_eq B ξ u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.mul_sum]
  have hnn : 0 ≤ ∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2
      = ‖((∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    _ = ‖∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, u k * star (u k') *
          ∑ h ∈ intervaloZ A, stdExp (ξ * ((k - k' : ℤ) : ℝ) * h)‖ := by rw [hc]
    _ ≤ ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, ‖u k * star (u k') *
          ∑ h ∈ intervaloZ A, stdExp (ξ * ((k - k' : ℤ) : ℝ) * h)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (norm_soma_geo_le A _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **A desigualdade de Gram** para a matriz `(e(ξhk))_{|h|≤A, |k|≤B}`. -/
theorem gram_le (A B : ℕ) (ξ : ℝ) (u : ℤ → ℂ) :
    ∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, u k * stdExp (ξ * h * k)‖ ^ 2 ≤
      gramZ A B ξ * ∑ k ∈ intervaloZ B, ‖u k‖ ^ 2 := by
  refine (norm_quad_le A B ξ u).trans ?_
  set g : ℤ → ℤ → ℝ := fun k k' => Real.linearExpBound (2 * A + 1) (ξ * ((k - k' : ℤ) : ℝ))
    with hg
  have hsym : ∀ k k', g k k' = g k' k := by
    intro k k'
    simp only [hg]
    rw [show ((k - k' : ℤ) : ℝ) = -((k' - k : ℤ) : ℝ) by push_cast; ring, mul_neg,
      linearExpBound_neg]
  have hg0 : ∀ k k', 0 ≤ g k k' := fun _ _ => Real.linearExpBound_nonneg _ _
  -- ‖u_k‖‖u_k'‖ ≤ (‖u_k‖² + ‖u_k'‖²)/2
  have h1 : ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, ‖u k‖ * ‖u k'‖ * g k k' ≤
      ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, ((‖u k‖ ^ 2 + ‖u k'‖ ^ 2) / 2) * g k k' :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖u k‖ - ‖u k'‖)]) (hg0 k k')
  have h2 : ∑ k ∈ intervaloZ B, ∑ k' ∈ intervaloZ B, ((‖u k‖ ^ 2 + ‖u k'‖ ^ 2) / 2) * g k k' =
      ∑ k ∈ intervaloZ B, ‖u k‖ ^ 2 * ∑ k' ∈ intervaloZ B, g k k' := by
    have e : ∀ k k', ((‖u k‖ ^ 2 + ‖u k'‖ ^ 2) / 2) * g k k' =
        ‖u k‖ ^ 2 * g k k' / 2 + ‖u k'‖ ^ 2 * g k' k / 2 := by
      intro k k'; rw [hsym k' k]; ring
    simp_rw [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k k' => ‖u k'‖ ^ 2 * g k' k / 2)]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  have h3 : ∑ k ∈ intervaloZ B, ‖u k‖ ^ 2 * ∑ k' ∈ intervaloZ B, g k k' ≤
      ∑ k ∈ intervaloZ B, ‖u k‖ ^ 2 * gramZ A B ξ :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (soma_desloc_le A B ξ hk) (sq_nonneg _)
  rw [← Finset.sum_mul] at h3
  linarith [mul_comm (gramZ A B ξ) (∑ k ∈ intervaloZ B, ‖u k‖ ^ 2)]

/-! ## 3. A forma bilinear do determinante -/

/-- `det(k, ℓ) = k₁ℓ₂ − k₂ℓ₁`. -/
def detZ (k ℓ : ℤ × ℤ) : ℤ := k.1 * ℓ.2 - k.2 * ℓ.1

/-- Cauchy–Schwarz para uma forma bilinear com a cota de Gram. -/
theorem bilinear_um_le (A B : ℕ) (ξ : ℝ) (w y : ℤ → ℂ) :
    ‖∑ h ∈ intervaloZ A, ∑ k ∈ intervaloZ B, w h * y k * stdExp (ξ * h * k)‖ ≤
      Real.sqrt (∑ h ∈ intervaloZ A, ‖w h‖ ^ 2) *
        Real.sqrt (gramZ A B ξ * ∑ k ∈ intervaloZ B, ‖y k‖ ^ 2) := by
  have e : ∑ h ∈ intervaloZ A, ∑ k ∈ intervaloZ B, w h * y k * stdExp (ξ * h * k) =
      ∑ h ∈ intervaloZ A, w h * ∑ k ∈ intervaloZ B, y k * stdExp (ξ * h * k) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e]
  calc ‖∑ h ∈ intervaloZ A, w h * ∑ k ∈ intervaloZ B, y k * stdExp (ξ * h * k)‖
      ≤ ∑ h ∈ intervaloZ A, ‖w h‖ * ‖∑ k ∈ intervaloZ B, y k * stdExp (ξ * h * k)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun h _ => norm_mul _ _))
    _ ≤ Real.sqrt (∑ h ∈ intervaloZ A, ‖w h‖ ^ 2) *
          Real.sqrt (∑ h ∈ intervaloZ A, ‖∑ k ∈ intervaloZ B, y k * stdExp (ξ * h * k)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gram_le A B ξ y))
          (Real.sqrt_nonneg _)

theorem gramZ_nonneg (A B : ℕ) (ξ : ℝ) : 0 ≤ gramZ A B ξ :=
  Finset.sum_nonneg fun _ _ => Real.linearExpBound_nonneg _ _

/-- **A forma bilinear do determinante** na caixa `[−A, A] × [−B, B]`. -/
theorem bilinear_det_le (A B : ℕ) (ξ : ℝ) (x y : ℤ × ℤ → ℂ) :
    ‖∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * stdExp (ξ * detZ k ℓ)‖ ≤
      gramZ A B ξ * Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
        Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := by
  set G := gramZ A B ξ with hG
  have hG0 : 0 ≤ G := gramZ_nonneg A B ξ
  -- w(k₁, ℓ₁) = Σ_{k₂} x(k₁, k₂) e(−ξ ℓ₁ k₂)
  set w : ℤ → ℤ → ℂ := fun k₁ ℓ₁ =>
    ∑ k₂ ∈ intervaloZ B, x (k₁, k₂) * stdExp ((-ξ) * ℓ₁ * k₂) with hw
  -- reescreve a soma
  set T : ℤ → ℤ → ℤ → ℤ → ℂ := fun k₁ k₂ ℓ₁ ℓ₂ =>
    x (k₁, k₂) * y (ℓ₁, ℓ₂) * stdExp (ξ * k₁ * ℓ₂) * stdExp ((-ξ) * ℓ₁ * k₂) with hT
  have hL : ∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * stdExp (ξ * detZ k ℓ) =
      ∑ k₁ ∈ intervaloZ A, ∑ k₂ ∈ intervaloZ B, ∑ ℓ₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
        T k₁ k₂ ℓ₁ ℓ₂ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun ℓ₂ _ => ?_
    simp only [hT]
    have e : ξ * ((detZ (k₁, k₂) (ℓ₁, ℓ₂) : ℤ) : ℝ) = ξ * k₁ * ℓ₂ + (-ξ) * ℓ₁ * k₂ := by
      unfold detZ; push_cast; ring
    rw [e, stdExp_add]
    ring
  have hR : ∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
        w k₁ ℓ₁ * y (ℓ₁, ℓ₂) * stdExp (ξ * k₁ * ℓ₂) =
      ∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B, ∑ k₂ ∈ intervaloZ B,
        T k₁ k₂ ℓ₁ ℓ₂ := by
    refine Finset.sum_congr rfl fun ℓ₁ _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun ℓ₂ _ => ?_
    simp only [hw, hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    ring
  have hreord : ∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
        ∑ k₂ ∈ intervaloZ B, T k₁ k₂ ℓ₁ ℓ₂ =
      ∑ k₁ ∈ intervaloZ A, ∑ k₂ ∈ intervaloZ B, ∑ ℓ₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
        T k₁ k₂ ℓ₁ ℓ₂ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have h1 : ∀ ℓ₁ : ℤ, ∑ ℓ₂ ∈ intervaloZ B, ∑ k₂ ∈ intervaloZ B, T k₁ k₂ ℓ₁ ℓ₂ =
        ∑ k₂ ∈ intervaloZ B, ∑ ℓ₂ ∈ intervaloZ B, T k₁ k₂ ℓ₁ ℓ₂ := fun ℓ₁ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun ℓ₁ _ => h1 ℓ₁]
    exact Finset.sum_comm
  have hS : ∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B,
        x k * y ℓ * stdExp (ξ * detZ k ℓ) =
      ∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
        w k₁ ℓ₁ * y (ℓ₁, ℓ₂) * stdExp (ξ * k₁ * ℓ₂) := by
    rw [hL, hR, hreord]
  rw [hS]
  -- para cada ℓ₁, Cauchy–Schwarz com Gram
  have hcada : ∀ ℓ₁ ∈ intervaloZ A,
      ‖∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B, w k₁ ℓ₁ * y (ℓ₁, ℓ₂) * stdExp (ξ * k₁ * ℓ₂)‖ ≤
        Real.sqrt (∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2) *
          (Real.sqrt G * Real.sqrt (∑ ℓ₂ ∈ intervaloZ B, ‖y (ℓ₁, ℓ₂)‖ ^ 2)) := by
    intro ℓ₁ _
    have := bilinear_um_le A B ξ (fun k₁ => w k₁ ℓ₁) (fun ℓ₂ => y (ℓ₁, ℓ₂))
    rw [Real.sqrt_mul hG0] at this
    exact this
  -- soma em ℓ₁ e Cauchy–Schwarz
  have hW : ∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2 ≤
      G * ∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ _ => ?_
    have := gram_le A B (-ξ) (fun k₂ => x (k₁, k₂))
    rw [gramZ_neg] at this
    exact this
  calc ‖∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ∑ ℓ₂ ∈ intervaloZ B,
          w k₁ ℓ₁ * y (ℓ₁, ℓ₂) * stdExp (ξ * k₁ * ℓ₂)‖
      ≤ ∑ ℓ₁ ∈ intervaloZ A, Real.sqrt (∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2) *
          (Real.sqrt G * Real.sqrt (∑ ℓ₂ ∈ intervaloZ B, ‖y (ℓ₁, ℓ₂)‖ ^ 2)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hcada)
    _ = Real.sqrt G * ∑ ℓ₁ ∈ intervaloZ A, Real.sqrt (∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2) *
          Real.sqrt (∑ ℓ₂ ∈ intervaloZ B, ‖y (ℓ₁, ℓ₂)‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
        ring
    _ ≤ Real.sqrt G * (Real.sqrt (∑ ℓ₁ ∈ intervaloZ A,
          Real.sqrt (∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2) ^ 2) *
          Real.sqrt (∑ ℓ₁ ∈ intervaloZ A, Real.sqrt (∑ ℓ₂ ∈ intervaloZ B, ‖y (ℓ₁, ℓ₂)‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt G * (Real.sqrt (∑ ℓ₁ ∈ intervaloZ A, ∑ k₁ ∈ intervaloZ A, ‖w k₁ ℓ₁‖ ^ 2) *
          Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2)) := by
        congr 2
        · congr 1
          refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · rw [Finset.sum_product]
          congr 1
          refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ Real.sqrt G * (Real.sqrt (G * ∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
          Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    _ = G * Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
          Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := by
        rw [Real.sqrt_mul hG0]
        have hss := Real.mul_self_sqrt hG0
        calc Real.sqrt G * (Real.sqrt G * Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
              Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2))
            = (Real.sqrt G * Real.sqrt G) *
                Real.sqrt (∑ k ∈ intervaloZ A ×ˢ intervaloZ B, ‖x k‖ ^ 2) *
                Real.sqrt (∑ ℓ ∈ intervaloZ A ×ˢ intervaloZ B, ‖y ℓ‖ ^ 2) := by ring
          _ = _ := by rw [hss]

/-! ## 4. O lema de Vinogradov para gramZ -/

theorem soma_simetrica (M : ℕ) (f : ℤ → ℝ) (hf : ∀ j, f (-j) = f j) :
    ∑ j ∈ intervaloZ M, f j = f 0 + 2 * ∑ m ∈ Finset.Icc 1 M, f (m : ℤ) := by
  induction M with
  | zero =>
    have e : intervaloZ 0 = {0} := by
      ext j; rw [mem_intervaloZ, Finset.mem_singleton]; push_cast; omega
    rw [e]
    simp
  | succ M ih =>
    have e : intervaloZ (M + 1) = insert (-((M + 1 : ℕ) : ℤ))
        (insert ((M + 1 : ℕ) : ℤ) (intervaloZ M)) := by
      ext j
      simp only [Finset.mem_insert, mem_intervaloZ]
      push_cast
      omega
    have h1 : ((M + 1 : ℕ) : ℤ) ∉ intervaloZ M := by
      rw [mem_intervaloZ]; push_cast; omega
    have h2 : -((M + 1 : ℕ) : ℤ) ∉ insert ((M + 1 : ℕ) : ℤ) (intervaloZ M) := by
      rw [Finset.mem_insert, mem_intervaloZ]; push_cast; omega
    rw [e, Finset.sum_insert h2, Finset.sum_insert h1, ih, Finset.sum_Icc_succ_top (by omega),
      hf]
    ring

theorem gramZ_le (A B : ℕ) {ξ : ℝ} {c : ℤ} {d : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime c.natAbs d) (hap : |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / (d : ℝ) ^ 2) :
    gramZ A B ξ ≤ (2 * A + 1 : ℝ) +
      2 * (((2 * B : ℕ) : ℝ) / d + 1) * (3 * ((2 * A + 1 : ℕ) : ℝ) + d * (1 + Real.log d)) := by
  unfold gramZ
  rw [soma_simetrica (2 * B) (fun j => Real.linearExpBound (2 * A + 1) (ξ * j))
    (fun j => by simp only [Int.cast_neg, mul_neg, linearExpBound_neg])]
  have hv := PaperLib.Real.sum_Icc_linearExpBound_le (M := 2 * B) (N := 2 * A + 1) hd hcop hap
  have e : ∑ m ∈ Finset.Icc 1 (2 * B), Real.linearExpBound (2 * A + 1) (ξ * ((m : ℤ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 (2 * B), Real.linearExpBound (2 * A + 1) ((m : ℝ) * ξ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Int.cast_natCast, mul_comm ξ (m : ℝ)]
  simp only [Int.cast_zero, mul_zero, Real.linearExpBound_zero_right]
  rw [e]
  push_cast at hv ⊢
  linarith

end H1Lichtman

#print axioms H1Lichtman.gram_le
#print axioms H1Lichtman.bilinear_det_le
#print axioms H1Lichtman.gramZ_le
