/-
# Os arcos maiores: o termo principal de uma célula   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). O termo principal Main c de uma célula é separado pela
  transformada de Fourier de ψ₁ (`separacao`) e limitado por integrais de |Cd|² e |Dd|² em janelas de
  comprimento 2π·w_c·X dos polinômios de Dirichlet dos dois lados.

DEFINIÇÕES
  fib c   = {x ∈ Gs × caixa : chave x = c}.
  Cdc c t = Σ_{x ∈ fib c} Wuc c x · u_x^{−it}.
  Ddc t   = Σ_{y ∈ Gs × caixa} Wv y · u_y^{it}.

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `ee_log_en`  : e(γ·a·log u) = u^{−i(−2πaγ)}.
  * `main_cota`  : se ∫ de |Cdc c|² em cada janela de comprimento 2πa (a = w_c X) é ≤ 2πa·VC para
                   |j| ≤ J₀ e ≤ 2πa·VC' para todo j, e o mesmo para Ddc com VD, então
                   |Main c| ≤ (λ/2)·Cpsi(24VC + 16VC'/(J₀ + 1)) + (λ⁻¹/2)·Cpsi(24VD + 16VD/(J₀ + 1)).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoE
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

namespace Dados

variable (D : Dados)

/-- A fibra da célula `c`. -/
noncomputable def fib (ε M N : ℝ) (c : ℕ × ℕ × ℕ) : Finset ((D.J → ℕ) × (ℕ × ℕ)) :=
  (D.Gs ×ˢ D.caixa).filter (fun x => D.chave ε M N x = c)

/-- O polinômio do lado u da célula `c`. -/
noncomputable def Cdc (ε β M N : ℝ) (j₀ : ℤ) (q : ℕ) (c : ℕ × ℕ × ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ D.fib ε M N c, D.Wuc ε β j₀ q c x * en (D.uval x.1 x.2) t

/-- O polinômio do lado u'. -/
noncomputable def Ddc (θ β : ℝ) (t : ℝ) : ℂ :=
  ∑ y ∈ D.Gs ×ˢ D.caixa, D.Wv θ β y.1 y.2 * en (D.uval y.1 y.2) (-t)

end Dados

theorem ee_log_en (γ a : ℝ) (u : ℕ) :
    ee (γ * (a * Real.log u)) = en u (-(2 * Real.pi * a) * γ) := by
  unfold ee en
  congr 1
  push_cast
  ring

theorem cont_Cdc (D : Dados) (ε β M N : ℝ) (j₀ : ℤ) (q : ℕ) (c : ℕ × ℕ × ℕ) :
    Continuous (D.Cdc ε β M N j₀ q c) := by
  unfold Dados.Cdc
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_en _)

theorem cont_Ddc (D : Dados) (θ β : ℝ) : Continuous (D.Ddc θ β) := by
  unfold Dados.Ddc
  exact continuous_finsetSum _ fun y _ => continuous_const.mul ((continuous_en _).comp continuous_neg)

theorem norm_Cdc_le (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (ε β M N : ℝ) (j₀ : ℤ) (q : ℕ) (c : ℕ × ℕ × ℕ) (t : ℝ) :
    ‖D.Cdc ε β M N j₀ q c t‖ ≤ (D.fib ε M N c).card * Lc := by
  unfold Dados.Cdc
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ D.fib ε M N c, ‖D.Wuc ε β j₀ q c x * en (D.uval x.1 x.2) t‖
      ≤ ∑ _x ∈ D.fib ε M N c, Lc := by
        refine sum_le_sum fun x _ => ?_
        rw [norm_mul, norm_en, mul_one]; exact norm_Wuc_le D hη0 hη1 hb ε β j₀ q c x
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem norm_Ddc_le (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (θ β : ℝ) (t : ℝ) :
    ‖D.Ddc θ β t‖ ≤ (D.Gs ×ˢ D.caixa).card * Lc := by
  unfold Dados.Ddc
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y ∈ D.Gs ×ˢ D.caixa, ‖D.Wv θ β y.1 y.2 * en (D.uval y.1 y.2) (-t)‖
      ≤ ∑ _y ∈ D.Gs ×ˢ D.caixa, Lc := by
        refine sum_le_sum fun y _ => ?_
        rw [norm_mul, norm_en, mul_one]; exact norm_Wv_le D hη0 hη1 hb θ β y.1 y.2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **O termo principal de uma célula.** -/
theorem main_cota (D : Dados) {ε β M N Lc : ℝ} {j₀ : ℤ} {q : ℕ} (θ : ℝ) (c : ℕ × ℕ × ℕ)
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1) (hb : ∀ n, |D.b n| ≤ Lc)
    (ha : 0 < (1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) {lam : ℝ} (hlam : 0 < lam)
    {VC VC' VD : ℝ} (J₀ : ℕ)
    (hVC : ∀ j : ℤ, j.natAbs ≤ J₀ →
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VC)
    (hVC' : ∀ j : ℤ,
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Cdc ε β M N j₀ q c t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VC')
    (hVD : ∀ j : ℤ,
      ∫ t in (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + 1 + β * D.Y))..
          (-(2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N))) * ((j : ℝ) + β * D.Y)),
        ‖D.Ddc θ β t‖ ^ 2
        ≤ 2 * Real.pi * ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N)) * VD) :
    ‖D.Main ε β M N j₀ q θ c‖
      ≤ (lam / 2) * (Cpsi * (24 * VC + 16 / ((J₀ : ℝ) + 1) * VC'))
        + (lam⁻¹ / 2) * (Cpsi * (24 * VD + 16 / ((J₀ : ℝ) + 1) * VD)) := by
  set a := (1 + ε) ^ (c.1 + c.2.1 + c.2.2) * (M * N) with hadef
  set ω := β * D.Y with hω
  have h2pa : 0 < 2 * Real.pi * a := by positivity
  -- separação
  have hsep := separacao (D.fib ε M N c) (D.Gs ×ˢ D.caixa) (D.Wuc ε β j₀ q c) (fun y => D.Wv θ β y.1 y.2)
    (fun x => a * Real.log (D.uval x.1 x.2)) (fun y => a * Real.log (D.uval y.1 y.2)) ω
  have hMain : D.Main ε β M N j₀ q θ c = ∑ x ∈ D.fib ε M N c, ∑ y ∈ D.Gs ×ˢ D.caixa,
      D.Wuc ε β j₀ q c x * D.Wv θ β y.1 y.2 *
        Phi ω (a * Real.log (D.uval x.1 x.2) - a * Real.log (D.uval y.1 y.2)) := by
    unfold Dados.Main Dados.fib
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    congr 2
    rw [hadef]; ring
  rw [hMain, hsep]
  -- C e D como polinômios de Dirichlet
  set C : ℝ → ℂ := fun ξ => ∑ x ∈ D.fib ε M N c, D.Wuc ε β j₀ q c x *
    ee ((ξ + ω) * (a * Real.log (D.uval x.1 x.2))) with hC
  set Dξ : ℝ → ℂ := fun ξ => ∑ y ∈ D.Gs ×ˢ D.caixa, D.Wv θ β y.1 y.2 *
    ee (-((ξ + ω) * (a * Real.log (D.uval y.1 y.2)))) with hDξ
  have hCeq : ∀ ξ, C ξ = D.Cdc ε β M N j₀ q c (-(2 * Real.pi * a) * (ξ + ω)) := by
    intro ξ
    rw [hC]; unfold Dados.Cdc
    refine sum_congr rfl fun x _ => ?_
    rw [ee_log_en]
  have hDeq : ∀ ξ, Dξ ξ = D.Ddc θ β (-(2 * Real.pi * a) * (ξ + ω)) := by
    intro ξ
    rw [hDξ]; unfold Dados.Ddc
    refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [← neg_mul, ee_log_en]
    congr 1; ring
  have hCc : Continuous C := by
    have : C = fun ξ => D.Cdc ε β M N j₀ q c (-(2 * Real.pi * a) * (ξ + ω)) := funext hCeq
    rw [this]; exact (cont_Cdc D ε β M N j₀ q c).comp (by fun_prop)
  have hDc : Continuous Dξ := by
    have : Dξ = fun ξ => D.Ddc θ β (-(2 * Real.pi * a) * (ξ + ω)) := funext hDeq
    rw [this]; exact (cont_Ddc D θ β).comp (by fun_prop)
  have hCb : ∀ ξ, ‖C ξ‖ ≤ (D.fib ε M N c).card * Lc := by
    intro ξ; rw [hCeq]; exact norm_Cdc_le D hη0 hη1 hb ε β M N j₀ q c _
  have hDb : ∀ ξ, ‖Dξ ξ‖ ≤ (D.Gs ×ˢ D.caixa).card * Lc := by
    intro ξ; rw [hDeq]; exact norm_Ddc_le D hη0 hη1 hb θ β _
  have hcota := separacao_cota hCc hDc hCb hDb hlam
  refine hcota.trans (add_le_add ?_ ?_)
  · -- lado C
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hF : Continuous (fun ξ => ‖C ξ‖ ^ 2) := hCc.norm.pow 2
    refine psiHat_janelas hF (fun ξ => sq_nonneg _) (Fm := ((D.fib ε M N c).card * Lc) ^ 2)
      (fun ξ => pow_le_pow_left₀ (norm_nonneg _) (hCb ξ) 2) J₀ ?_ ?_
    · intro j hj
      have e := janela_xi (D.Cdc ε β M N j₀ q c) (by positivity : 0 < a) ω j
      simp_rw [hCeq]
      rw [e]
      have := hVC j hj
      calc (2 * Real.pi * a)⁻¹ * _ ≤ (2 * Real.pi * a)⁻¹ * (2 * Real.pi * a * VC) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h2pa.le)
        _ = VC := by field_simp
    · intro j
      have e := janela_xi (D.Cdc ε β M N j₀ q c) (by positivity : 0 < a) ω j
      simp_rw [hCeq]
      rw [e]
      have := hVC' j
      calc (2 * Real.pi * a)⁻¹ * _ ≤ (2 * Real.pi * a)⁻¹ * (2 * Real.pi * a * VC') :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h2pa.le)
        _ = VC' := by field_simp
  · -- lado D
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hF : Continuous (fun ξ => ‖Dξ ξ‖ ^ 2) := hDc.norm.pow 2
    have hjan : ∀ j : ℤ, ∫ ξ in (j : ℝ)..(j + 1), ‖Dξ ξ‖ ^ 2 ≤ VD := by
      intro j
      have e := janela_xi (D.Ddc θ β) (by positivity : 0 < a) ω j
      simp_rw [hDeq]
      rw [e]
      have := hVD j
      calc (2 * Real.pi * a)⁻¹ * _ ≤ (2 * Real.pi * a)⁻¹ * (2 * Real.pi * a * VD) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.mpr h2pa.le)
        _ = VD := by field_simp
    exact psiHat_janelas hF (fun ξ => sq_nonneg _) (Fm := ((D.Gs ×ˢ D.caixa).card * Lc) ^ 2)
      (fun ξ => pow_le_pow_left₀ (norm_nonneg _) (hDb ξ) 2) J₀ (fun j _ => hjan j) hjan

end H1Lichtman

#print axioms H1Lichtman.main_cota
