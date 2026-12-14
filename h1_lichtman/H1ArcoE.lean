/-
# Os arcos maiores: o erro total das células   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo soma, sobre todos os pares, o erro das
  trocas feitas nas células: Iθ θ = Σ_c Main c + erro.

DEFINIÇÕES
  coefErro = Lc²·(4ε(Lη + 4π|β|Y) + (Lψ + 2π|β|Y)(576ε + 1296/(MN))).

O QUE ESTÁ PROVADO (com as hipóteses escritas no enunciado)
  * `erro_celulas` : |Iθ θ − Σ_c Main c| ≤ coefErro·(#Gs)²·608·K(1 + log K)³.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas no enunciado.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoD
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

theorem mem_Gs (D : Dados) {g : D.J → ℕ} :
    g ∈ D.Gs ↔ g ∈ Afam D.α D.x D.J ∧ (D.Y ≤ aProd g ∧ (aProd g : ℝ) ≤ 4 * D.Y) := by
  unfold Dados.Gs; exact mem_filter

/-- **O erro total das células.** -/
theorem erro_celulas (D : Dados) {ε β M N Lc Lη Lψ : ℝ} {j₀ : ℤ} {q K : ℕ} (θ : ℝ)
    (hY : 0 < D.Y) (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4)
    (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hLη : ∀ a b, |D.η a - D.η b| ≤ Lη * |a - b|) (hLη0 : 0 ≤ Lη)
    (hLψ : ∀ a b, |psi1 a - psi1 b| ≤ Lψ * |a - b|) (hLψ0 : 0 ≤ Lψ)
    (hb : ∀ n, |D.b n| ≤ Lc)
    (hθ : θ = (j₀ : ℝ) / q + β) (hε : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hM : 0 < M) (hN : 0 < N) (hX : 18 ≤ M * N)
    (hbm : ∀ m ∈ Ioc D.u₁ D.v₁, M < m ∧ (m : ℝ) ≤ 2 * M)
    (hbn : ∀ n ∈ Ioc D.u₂ D.v₂, N < n ∧ (n : ℝ) ≤ 2 * N)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) :
    ‖D.Iθ θ - ∑ c ∈ (D.Gs ×ˢ D.caixa).image (D.chave ε M N), D.Main ε β M N j₀ q θ c‖
      ≤ Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y)) +
          (Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N))) *
        ((D.Gs.card : ℝ) ^ 2 * (608 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  classical
  set coef := Lc ^ 2 * (4 * ε * (Lη + 4 * Real.pi * (|β| * D.Y)) +
      (Lψ + 2 * Real.pi * (|β| * D.Y)) * (576 * ε + 1296 / (M * N))) with hcoef
  set S := D.Gs ×ˢ D.caixa with hS
  set T : (D.J → ℕ) × (ℕ × ℕ) → (D.J → ℕ) × (ℕ × ℕ) → ℂ := fun x y =>
    D.Wu θ β x.1 x.2 * D.Wv θ β y.1 y.2 *
      Phi (β * D.Y) (((D.uval x.1 x.2 : ℝ) - (D.uval y.1 y.2 : ℝ)) / D.Y) with hT
  set G : ℕ × ℕ × ℕ → (D.J → ℕ) × (ℕ × ℕ) → (D.J → ℕ) × (ℕ × ℕ) → ℂ := fun c x y =>
    D.Wuc ε β j₀ q c x * D.Wv θ β y.1 y.2 *
      Phi (β * D.Y) ((1 + ε) ^ (c.1 + c.2.1 + c.2.2) *
        ((M * N) * (Real.log (D.uval x.1 x.2) - Real.log (D.uval y.1 y.2)))) with hG
  -- Iθ como soma dupla sobre S
  have hI : D.Iθ θ = ∑ x ∈ S, ∑ y ∈ S, T x y := by
    rw [Iθ_pesos D hY hηs θ β, hS, sum_product]
    refine sum_congr rfl fun g _ => sum_congr rfl fun P _ => ?_
    rw [sum_product]
  -- por fibras
  set Kc := S.image (D.chave ε M N) with hKc
  have hmaps : ∀ x ∈ S, D.chave ε M N x ∈ Kc := fun x hx => mem_image_of_mem _ hx
  have hfib : ∑ x ∈ S, ∑ y ∈ S, T x y
      = ∑ c ∈ Kc, ∑ x ∈ S.filter (fun x => D.chave ε M N x = c), ∑ y ∈ S, T x y :=
    (sum_fiberwise_of_maps_to hmaps (fun x => ∑ y ∈ S, T x y)).symm
  have hMain : ∀ c, D.Main ε β M N j₀ q θ c
      = ∑ x ∈ S.filter (fun x => D.chave ε M N x = c), ∑ y ∈ S, G c x y := fun c => rfl
  rw [hI, hfib]
  simp_rw [hMain]
  rw [← sum_sub_distrib]
  -- cada termo
  have hterm : ∀ x ∈ S, ∀ y ∈ S, ‖T x y - G (D.chave ε M N x) x y‖
      ≤ coef * janelaL (aProd y.1) (aProd x.1) D.Y (x.2.1 * x.2.2) (y.2.1 * y.2.2) := by
    intro x hx y hy
    rw [hS, mem_product] at hx hy
    have hgx := ((mem_Gs D).mp hx.1).2
    have hgy := ((mem_Gs D).mp hy.1).2
    unfold Dados.caixa at hx hy
    rw [mem_product] at hx hy
    obtain ⟨hm1, hm2⟩ := hbm _ hx.2.1
    obtain ⟨hn1, hn2⟩ := hbn _ hx.2.2
    obtain ⟨hr1, hr2⟩ := hbm _ hy.2.1
    obtain ⟨hs1, hs2⟩ := hbn _ hy.2.2
    exact termo_erro D θ hY hη0 hη1 hLη hLη0 hLψ hLψ0 hb hθ hε hε1 hM hN hX hgx.1 hgx.2 hgy.1 hgy.2
      hm1 hm2 hn1 hn2 hr1 hr2 hs1 hs2
  calc ‖∑ c ∈ Kc, (∑ x ∈ S.filter (fun x => D.chave ε M N x = c), ∑ y ∈ S, T x y
          - ∑ x ∈ S.filter (fun x => D.chave ε M N x = c), ∑ y ∈ S, G c x y)‖
      ≤ ∑ c ∈ Kc, ∑ x ∈ S.filter (fun x => D.chave ε M N x = c), ∑ y ∈ S,
          coef * janelaL (aProd y.1) (aProd x.1) D.Y (x.2.1 * x.2.2) (y.2.1 * y.2.2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c _ => ?_)
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
        rw [← sum_sub_distrib]
        refine (norm_sum_le _ _).trans (sum_le_sum fun y hy => ?_)
        have hc : D.chave ε M N x = c := (mem_filter.mp hx).2
        rw [← hc]
        exact hterm x (mem_filter.mp hx).1 y hy
    _ = ∑ x ∈ S, ∑ y ∈ S,
          coef * janelaL (aProd y.1) (aProd x.1) D.Y (x.2.1 * x.2.2) (y.2.1 * y.2.2) :=
        sum_fiberwise_of_maps_to hmaps (fun x => ∑ y ∈ S,
          coef * janelaL (aProd y.1) (aProd x.1) D.Y (x.2.1 * x.2.2) (y.2.1 * y.2.2))
    _ = coef * ∑ g ∈ D.Gs, ∑ f ∈ D.Gs, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
          janelaL (aProd f) (aProd g) D.Y (P.1 * P.2) (P'.1 * P'.2) := by
        rw [hS, sum_product, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        simp_rw [sum_product]
        rw [Finset.sum_comm (s := D.caixa) (t := D.Gs), mul_sum]
        refine sum_congr rfl fun f _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun P _ => ?_
        rw [mul_sum]
    _ ≤ coef * ∑ _g ∈ D.Gs, ∑ _f ∈ D.Gs, 608 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
        have hc0 : 0 ≤ coef := by
          rw [hcoef]
          have : 0 ≤ 1296 / (M * N) := by positivity
          positivity
        apply mul_le_mul_of_nonneg_left _ hc0
        refine sum_le_sum fun g hg => sum_le_sum fun f hf => ?_
        have hg1 := ((mem_Gs D).mp hg).2.1
        have hf1 := ((mem_Gs D).mp hf).2.1
        exact conta_larga D.caixa K hK hY hf1 hg1
    _ = coef * ((D.Gs.card : ℝ) ^ 2 * (608 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

end H1Lichtman

#print axioms H1Lichtman.erro_celulas
