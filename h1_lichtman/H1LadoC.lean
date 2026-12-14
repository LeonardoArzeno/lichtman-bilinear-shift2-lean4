/-
# O lado u de uma célula: classes de resíduo e fatoração B·M·N   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). No arco de θ = j/q + β, o polinômio do lado u de uma
  célula tem a fase e(j·a(mn + 2)/q), que só depende dos resíduos de (a, m, n) mod q; separado em q³
  classes, cada classe é um produto B·M·N, ao qual se aplica `janela_BMN`. É o papel da expansão
  (8.4) de Lichtman (que usa caracteres; aqui usamos classes de resíduo).

DEFINIÇÕES
  res3 q a m n   = ((a : ZMod q), (m : ZMod q), (n : ZMod q)).
  Cd …           = Σ_{g ∈ G} Σ_{m ∈ Am} Σ_{n ∈ An} Ψ(res3 q a_g m n)·ν(m)·b(n)·(a_g m n)^{−it}.
  Bρ, Mρ, Nρ     = os três fatores restritos à classe ρ.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `Cd_classes`   : Cd(t) = Σ_ρ Ψ(ρ)·Bρ(t)·Mρ(t)·Nρ(t).
  * `Cd_quad`      : |Cd(t)|² ≤ q³·Σ_ρ |Bρ Mρ Nρ|²   (|Ψ| ≤ 1).
  * `Cd_janela`    : ∫_{janela} |Cd|² ≤ q³·Σ_ρ ∫_{janela} |Bρ Mρ Nρ|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Eta
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-- Os três resíduos mod q. -/
def res3 (q a m n : ℕ) : ZMod q × ZMod q × ZMod q := ((a : ZMod q), (m : ZMod q), (n : ZMod q))

/-- O polinômio do lado u de uma célula. -/
noncomputable def Cd {J : Finset ℕ} (q : ℕ) (Ψ : ZMod q × ZMod q × ZMod q → ℂ)
    (G : Finset (J → ℕ)) (Am An : Finset ℕ) (ν b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ g ∈ G, ∑ m ∈ Am, ∑ n ∈ An,
    Ψ (res3 q (aProd g) m n) * (ν m * b n) * en (aProd g * m * n) t

/-- Fator B restrito à classe. -/
def Gres {J : Finset ℕ} (q : ℕ) (G : Finset (J → ℕ)) (r : ZMod q) : Finset (J → ℕ) :=
  G.filter (fun g => ((aProd g : ℕ) : ZMod q) = r)

/-- Coeficiente restrito à classe. -/
def coefRes (q : ℕ) (c : ℕ → ℂ) (r : ZMod q) (n : ℕ) : ℂ :=
  if ((n : ℕ) : ZMod q) = r then c n else 0

/-- Colapso de uma soma sobre classes. -/
theorem colapsa {ι R : Type*} [Fintype R] [DecidableEq R] (G : Finset ι) (r : ι → R)
    (x : ι → ℂ) (F : R → ℂ) :
    ∑ ρ : R, F ρ * (∑ g ∈ G, if r g = ρ then x g else 0) = ∑ g ∈ G, x g * F (r g) := by
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (r g)]
  · simp only [if_true]; ring
  · intro ρ _ hρ; rw [if_neg (Ne.symm hρ), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem bpol_Gres {J : Finset ℕ} (q : ℕ) (G : Finset (J → ℕ)) (r : ZMod q) (t : ℝ) :
    bpol (Gres q G r) t = ∑ g ∈ G, if ((aProd g : ℕ) : ZMod q) = r then en (aProd g) t else 0 := by
  unfold bpol Gres
  rw [sum_filter]

theorem dpol_coefRes (q : ℕ) (c : ℕ → ℂ) (r : ZMod q) (A : Finset ℕ) (t : ℝ) :
    dpol (coefRes q c r) A t = ∑ n ∈ A, if ((n : ℕ) : ZMod q) = r then c n * en n t else 0 := by
  unfold dpol coefRes
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

theorem Cd_classes {J : Finset ℕ} (q : ℕ) [NeZero q] (Ψ : ZMod q × ZMod q × ZMod q → ℂ)
    (G : Finset (J → ℕ)) (Am An : Finset ℕ) (ν b : ℕ → ℂ)
    (hG : ∀ g ∈ G, 1 ≤ aProd g) (hAm : ∀ m ∈ Am, 1 ≤ m) (hAn : ∀ n ∈ An, 1 ≤ n) (t : ℝ) :
    Cd q Ψ G Am An ν b t
      = ∑ ρ : ZMod q × ZMod q × ZMod q, Ψ ρ *
          (bpol (Gres q G ρ.1) t * dpol (coefRes q ν ρ.2.1) Am t * dpol (coefRes q b ρ.2.2) An t) := by
  classical
  -- lado direito, em três somas encaixadas
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- reorganiza: Σ_{ρ₁} B(ρ₁) · Σ_{ρ₂} M(ρ₂) · Σ_{ρ₃} N(ρ₃) Ψ
  have e1 : ∀ (ρ₁ : ZMod q) (ρ₂ : ZMod q),
      ∑ ρ₃ : ZMod q, Ψ (ρ₁, ρ₂, ρ₃) * (bpol (Gres q G ρ₁) t * dpol (coefRes q ν ρ₂) Am t *
          dpol (coefRes q b ρ₃) An t)
        = bpol (Gres q G ρ₁) t * dpol (coefRes q ν ρ₂) Am t *
            ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, ρ₂, (n : ZMod q)) := by
    intro ρ₁ ρ₂
    have := colapsa An (fun n => ((n : ℕ) : ZMod q)) (fun n => b n * en n t)
      (fun ρ₃ => Ψ (ρ₁, ρ₂, ρ₃))
    rw [← this, mul_sum]
    refine sum_congr rfl fun ρ₃ _ => ?_
    rw [dpol_coefRes q b ρ₃ An t]
    ring
  simp_rw [e1]
  have e2 : ∀ ρ₁ : ZMod q,
      ∑ ρ₂ : ZMod q, bpol (Gres q G ρ₁) t * dpol (coefRes q ν ρ₂) Am t *
          ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, ρ₂, (n : ZMod q))
        = bpol (Gres q G ρ₁) t *
            ∑ m ∈ Am, (ν m * en m t) * ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, (m : ZMod q), (n : ZMod q)) := by
    intro ρ₁
    have := colapsa Am (fun m => ((m : ℕ) : ZMod q)) (fun m => ν m * en m t)
      (fun ρ₂ => ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, ρ₂, (n : ZMod q)))
    rw [← this, mul_sum]
    refine sum_congr rfl fun ρ₂ _ => ?_
    rw [dpol_coefRes q ν ρ₂ Am t]
    ring
  simp_rw [e2]
  have e3 := colapsa G (fun g => ((aProd g : ℕ) : ZMod q)) (fun g => en (aProd g) t)
    (fun ρ₁ => ∑ m ∈ Am, (ν m * en m t) * ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, (m : ZMod q), (n : ZMod q)))
  have e4 : ∑ ρ₁ : ZMod q, bpol (Gres q G ρ₁) t *
        ∑ m ∈ Am, (ν m * en m t) * ∑ n ∈ An, (b n * en n t) * Ψ (ρ₁, (m : ZMod q), (n : ZMod q))
      = ∑ ρ₁ : ZMod q, (∑ m ∈ Am, (ν m * en m t) * ∑ n ∈ An, (b n * en n t) *
            Ψ (ρ₁, (m : ZMod q), (n : ZMod q))) *
          (∑ g ∈ G, if ((aProd g : ℕ) : ZMod q) = ρ₁ then en (aProd g) t else 0) := by
    refine sum_congr rfl fun ρ₁ _ => ?_
    rw [bpol_Gres]; ring
  rw [e4, e3]
  unfold Cd res3
  refine sum_congr rfl fun g hg => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← en_mul (Nat.mul_pos (hG g hg) (hAm m hm)) (hAn n hn), ← en_mul (hG g hg) (hAm m hm)]
  ring

theorem norm_soma_quad {R : Type*} [Fintype R] (c v : R → ℂ) (hc : ∀ ρ, ‖c ρ‖ ≤ 1) :
    ‖∑ ρ : R, c ρ * v ρ‖ ^ 2 ≤ (Fintype.card R : ℝ) * ∑ ρ : R, ‖v ρ‖ ^ 2 := by
  have h1 : ‖∑ ρ : R, c ρ * v ρ‖ ≤ ∑ ρ : R, 1 * ‖v ρ‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun ρ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hc ρ) (norm_nonneg _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset R) (fun _ => (1 : ℝ)) (fun ρ => ‖v ρ‖)
  have h3 : ∑ _ρ : R, (1 : ℝ) ^ 2 = Fintype.card R := by simp
  rw [h3] at h2
  calc ‖∑ ρ : R, c ρ * v ρ‖ ^ 2 ≤ (∑ ρ : R, 1 * ‖v ρ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- **O lado u de uma célula numa janela.** -/
theorem Cd_janela {J : Finset ℕ} (q : ℕ) [NeZero q] (Ψ : ZMod q × ZMod q × ZMod q → ℂ)
    (hΨ : ∀ ρ, ‖Ψ ρ‖ ≤ 1) (G : Finset (J → ℕ)) (Am An : Finset ℕ) (ν b : ℕ → ℂ)
    (hG : ∀ g ∈ G, 1 ≤ aProd g) (hAm : ∀ m ∈ Am, 1 ≤ m) (hAn : ∀ n ∈ An, 1 ≤ n)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    ∫ t in s₀..s₁, ‖Cd q Ψ G Am An ν b t‖ ^ 2
      ≤ (q : ℝ) ^ 3 * ∑ ρ : ZMod q × ZMod q × ZMod q,
          ∫ t in s₀..s₁, ‖bpol (Gres q G ρ.1) t * dpol (coefRes q ν ρ.2.1) Am t *
            dpol (coefRes q b ρ.2.2) An t‖ ^ 2 := by
  have hcard : (Fintype.card (ZMod q × ZMod q × ZMod q) : ℝ) = (q : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]; push_cast; ring
  have hcont : ∀ ρ : ZMod q × ZMod q × ZMod q, Continuous (fun t => ‖bpol (Gres q G ρ.1) t *
      dpol (coefRes q ν ρ.2.1) Am t * dpol (coefRes q b ρ.2.2) An t‖ ^ 2) := by
    intro ρ
    exact (((continuous_bpol _).mul (continuous_dpol _ _)).mul (continuous_dpol _ _)).norm.pow 2
  have hpt : ∀ t, ‖Cd q Ψ G Am An ν b t‖ ^ 2
      ≤ (q : ℝ) ^ 3 * ∑ ρ : ZMod q × ZMod q × ZMod q, ‖bpol (Gres q G ρ.1) t *
          dpol (coefRes q ν ρ.2.1) Am t * dpol (coefRes q b ρ.2.2) An t‖ ^ 2 := by
    intro t
    rw [Cd_classes q Ψ G Am An ν b hG hAm hAn t, ← hcard]
    exact norm_soma_quad Ψ _ hΨ
  have hCd : Continuous (fun t => ‖Cd q Ψ G Am An ν b t‖ ^ 2) := by
    have : (fun t => Cd q Ψ G Am An ν b t) = fun t => ∑ ρ : ZMod q × ZMod q × ZMod q, Ψ ρ *
        (bpol (Gres q G ρ.1) t * dpol (coefRes q ν ρ.2.1) Am t * dpol (coefRes q b ρ.2.2) An t) := by
      ext t; exact Cd_classes q Ψ G Am An ν b hG hAm hAn t
    rw [show (fun t => ‖Cd q Ψ G Am An ν b t‖ ^ 2) = fun t => ‖(fun t => Cd q Ψ G Am An ν b t) t‖ ^ 2
      from rfl, this]
    refine (continuous_finsetSum _ fun ρ _ => continuous_const.mul ?_).norm.pow 2
    exact ((continuous_bpol _).mul (continuous_dpol _ _)).mul (continuous_dpol _ _)
  calc ∫ t in s₀..s₁, ‖Cd q Ψ G Am An ν b t‖ ^ 2
      ≤ ∫ t in s₀..s₁, (q : ℝ) ^ 3 * ∑ ρ : ZMod q × ZMod q × ZMod q, ‖bpol (Gres q G ρ.1) t *
          dpol (coefRes q ν ρ.2.1) Am t * dpol (coefRes q b ρ.2.2) An t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hs (hCd.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ fun ρ _ => hcont ρ)).intervalIntegrable _ _)
          (fun t _ => hpt t)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        intro ρ _
        exact (hcont ρ).intervalIntegrable _ _

end H1Lichtman

#print axioms H1Lichtman.Cd_classes
#print axioms H1Lichtman.Cd_janela
