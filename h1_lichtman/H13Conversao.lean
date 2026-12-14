/-
# A conversão da medida dos estados para a contagem em (posição, produto)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lü–Wang–Wu (4.45): multiplicar por √m converte a medida
  produto dos estados na medida de contagem; os fatores de ponta ficam multiplicadores limitados, e o
  operador da aresta limpa passa a ter o núcleo da `reducao_fourier`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `reducao_fourier_fs` : `reducao_fourier` com as posições num Finset.
  * `conversao_fourier` : num espaço finito de estados com medida m > 0, se (π, ζ) (posição, produto) é
    injetiva, |D_s|, |D_t| ≤ D, D_s ≠ 0 ⟹ (π s, ζ s) ∈ V × G, D_t ≠ 0 ⟹ (π s, ζ s) ∈ V × F, e o núcleo é
        K(s, s') = √(m s')/√(m s)·D_s(s)·D_t(s')·c(π s, π s')·∫₀¹ 𝟙_S(θ)e(θ(n(π s, π s') + 2ζ s − 2ζ s'))dθ,
    e as matrizes c·e(θn) têm norma ≤ Λ nas posições V para θ ∈ S, então
        Σ_s m(s)|Σ_{s'} K(s,s')u(s')|² ≤ D⁴Λ²·Σ_s m(s)|u(s)|².

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * a cota Λ: `matriz_posicao` (H13MatrizPosicao) com θ fora dos arcos maiores (`longe_de_menor`).
-/
import H13MatrizPosicao
import H13Parseval
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. `reducao_fourier` com posições num Finset -/

theorem reducao_fourier_fs {α : Type*} [DecidableEq α] (V : Finset α) {s : Set ℝ}
    (hs : MeasurableSet s) (c : α → α → ℂ) (n : α → α → ℤ) (G F : Finset ℤ) {Λ : ℝ}
    (hΛ : ∀ θ ∈ s, ∀ u : α → ℂ,
      ∑ k ∈ V, ‖∑ ℓ ∈ V, c k ℓ * ee (θ * n k ℓ) * u ℓ‖ ^ 2 ≤ Λ ^ 2 * ∑ ℓ ∈ V, ‖u ℓ‖ ^ 2)
    (f : α → ℤ → ℂ) :
    ∑ k ∈ V, ∑ b ∈ G, ‖∑ ℓ ∈ V, ∑ a ∈ F, c k ℓ *
        (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
        f ℓ a‖ ^ 2
      ≤ Λ ^ 2 * ∑ ℓ ∈ V, ∑ a ∈ F, ‖f ℓ a‖ ^ 2 := by
  have hΛ' : ∀ θ ∈ s, ∀ u : ↥V → ℂ,
      ∑ k : ↥V, ‖∑ ℓ : ↥V, c k ℓ * ee (θ * n k ℓ) * u ℓ‖ ^ 2 ≤ Λ ^ 2 * ∑ ℓ : ↥V, ‖u ℓ‖ ^ 2 := by
    intro θ hθ u
    set u' : α → ℂ := fun v => if h : v ∈ V then u ⟨v, h⟩ else 0 with hu'
    have hu : ∀ ℓ : ↥V, u ℓ = u' ℓ := by
      intro ℓ; simp only [hu', dif_pos ℓ.2]
    have h := hΛ θ hθ u'
    simp_rw [hu]
    rw [Finset.sum_coe_sort V (fun ℓ => ‖u' ℓ‖ ^ 2)]
    have e : ∀ k : ↥V, ∑ ℓ : ↥V, c k ℓ * ee (θ * n k ℓ) * u' ℓ =
        ∑ ℓ ∈ V, c k ℓ * ee (θ * n k ℓ) * u' ℓ :=
      fun k => Finset.sum_coe_sort V (fun ℓ => c k ℓ * ee (θ * n k ℓ) * u' ℓ)
    simp_rw [e]
    rw [Finset.sum_coe_sort V (fun k => ‖∑ ℓ ∈ V, c k ℓ * ee (θ * n k ℓ) * u' ℓ‖ ^ 2)]
    exact h
  have h := reducao_fourier (ι := ↥V) (κ := ↥V) hs (fun k ℓ => c k ℓ) (fun k ℓ => n k ℓ) G F
    hΛ' (fun ℓ a => f ℓ a)
  have e1 : ∀ (k : ↥V) (b : ℤ), ∑ ℓ : ↥V, ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a = ∑ ℓ ∈ V, ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a := fun k b => Finset.sum_coe_sort V (fun ℓ => ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a)
  simp_rw [e1] at h
  rw [Finset.sum_coe_sort V (fun k => ∑ b ∈ G, ‖∑ ℓ ∈ V, ∑ a ∈ F, c k ℓ *
      (∫ θ in (0 : ℝ)..1, s.indicator (fun θ => ee (θ * ((n k ℓ + 2 * b - 2 * a : ℤ) : ℝ))) θ) *
      f ℓ a‖ ^ 2),
    Finset.sum_coe_sort V (fun ℓ => ∑ a ∈ F, ‖f ℓ a‖ ^ 2)] at h
  exact h

/-! ## 2. A conversão da medida dos estados -/

/-- **Conversão** (LWW (4.45)): um operador nos estados com núcleo
`√(m s')/√(m s)·D_s(s)·D_t(s')·c(π s, π s')·∫_S e(θ(n + 2ζ s − 2ζ s'))` tem norma em L²(m) ≤ D²·Λ, se
`(π, ζ)` é injetiva e as matrizes `c·e(θ n)` nas posições têm norma ≤ Λ para θ ∈ S. -/
theorem conversao_fourier {σ α : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (m : σ → ℝ) (hm : ∀ s, 0 < m s) (π : σ → α) (ζ : σ → ℤ)
    (hinj : ∀ s s', π s = π s' → ζ s = ζ s' → s = s')
    (V : Finset α) (G F : Finset ℤ) (Ds Dt : σ → ℂ) {Dm : ℝ} (hDm : 0 ≤ Dm)
    (hDs : ∀ s, ‖Ds s‖ ≤ Dm) (hDt : ∀ s, ‖Dt s‖ ≤ Dm)
    (hsS : ∀ s, Ds s ≠ 0 → π s ∈ V ∧ ζ s ∈ G) (hsT : ∀ s, Dt s ≠ 0 → π s ∈ V ∧ ζ s ∈ F)
    {S : Set ℝ} (hS : MeasurableSet S) (c : α → α → ℂ) (n : α → α → ℤ) {Λ : ℝ}
    (hΛ : ∀ θ ∈ S, ∀ u : α → ℂ,
      ∑ k ∈ V, ‖∑ ℓ ∈ V, c k ℓ * ee (θ * n k ℓ) * u ℓ‖ ^ 2 ≤ Λ ^ 2 * ∑ ℓ ∈ V, ‖u ℓ‖ ^ 2)
    (K : σ → σ → ℂ)
    (hK : ∀ s s', K s s' = ((Real.sqrt (m s') / Real.sqrt (m s) : ℝ) : ℂ) * Ds s * Dt s' *
      c (π s) (π s') * ∫ θ in (0 : ℝ)..1,
        S.indicator (fun θ => ee (θ * ((n (π s) (π s') + 2 * ζ s - 2 * ζ s' : ℤ) : ℝ))) θ)
    (u : σ → ℂ) :
    ∑ s, m s * ‖∑ s', K s s' * u s'‖ ^ 2 ≤ Dm ^ 4 * Λ ^ 2 * ∑ s, m s * ‖u s‖ ^ 2 := by
  set I : α → α → ℤ → ℤ → ℂ := fun v v' b a => ∫ θ in (0 : ℝ)..1,
    S.indicator (fun θ => ee (θ * ((n v v' + 2 * b - 2 * a : ℤ) : ℝ))) θ with hI
  set ut : σ → ℂ := fun s' => ((Real.sqrt (m s') : ℝ) : ℂ) * u s' with hut
  set f : α → ℤ → ℂ := fun v' a =>
    ∑ s' ∈ Finset.univ.filter (fun s' => π s' = v' ∧ ζ s' = a), Dt s' * ut s' with hf
  set Φ : α → ℤ → ℂ := fun v b => ∑ v' ∈ V, ∑ a ∈ F, c v v' * I v v' b a * f v' a with hΦ
  -- (1) a soma em s' agrupada por (π, ζ)
  have hgrupo : ∀ s, Ds s ≠ 0 →
      ((Real.sqrt (m s) : ℝ) : ℂ) * ∑ s', K s s' * u s' = Ds s * Φ (π s) (ζ s) := by
    intro s hs
    have hms : Real.sqrt (m s) ≠ 0 := (Real.sqrt_pos.mpr (hm s)).ne'
    have e1 : ((Real.sqrt (m s) : ℝ) : ℂ) * ∑ s', K s s' * u s' =
        Ds s * ∑ s', Dt s' * c (π s) (π s') * I (π s) (π s') (ζ s) (ζ s') * ut s' := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [hK s s']
      simp only [hI, hut]
      have hms' : ((Real.sqrt (m s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hms
      generalize (∫ θ in (0 : ℝ)..1, S.indicator
        (fun θ => ee (θ * ((n (π s) (π s') + 2 * ζ s - 2 * ζ s' : ℤ) : ℝ))) θ) = J
      rw [Complex.ofReal_div]
      field_simp
    rw [e1]
    congr 1
    -- Σ_{s'} = Σ_{v'∈V} Σ_{a∈F} Σ_{s' : (π,ζ) = (v',a)}
    have e2 : ∀ s', Dt s' * c (π s) (π s') * I (π s) (π s') (ζ s) (ζ s') * ut s' =
        ∑ v' ∈ V, ∑ a ∈ F, if π s' = v' ∧ ζ s' = a then
          c (π s) v' * I (π s) v' (ζ s) a * (Dt s' * ut s') else 0 := by
      intro s'
      by_cases h0 : Dt s' = 0
      · simp [h0]
      · obtain ⟨hv', ha'⟩ := hsT s' h0
        rw [Finset.sum_eq_single (π s'), Finset.sum_eq_single (ζ s'), if_pos ⟨rfl, rfl⟩]
        · ring
        · intro a _ hne; rw [if_neg (fun h => hne h.2.symm)]
        · intro h; exact absurd ha' h
        · intro v' _ hne
          refine Finset.sum_eq_zero (fun a _ => ?_)
          rw [if_neg (fun h => hne h.1.symm)]
        · intro h; exact absurd hv' h
    simp_rw [e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hΦ, hf]
    rw [Finset.mul_sum, ← Finset.sum_filter]
  -- (2) a cota pontual com D_s
  have hpt : ∀ s, m s * ‖∑ s', K s s' * u s'‖ ^ 2 ≤
      Dm ^ 2 * (if Ds s ≠ 0 then ‖Φ (π s) (ζ s)‖ ^ 2 else 0) := by
    intro s
    by_cases hs : Ds s = 0
    · have hK0 : ∀ s', K s s' = 0 := by intro s'; rw [hK s s', hs]; ring
      simp [hK0, hs]
    · rw [if_pos hs]
      have h1 := congrArg (fun z => ‖z‖ ^ 2) (hgrupo s hs)
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hm s).le] at h1
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (norm_nonneg _) (hDs s) 2
  -- (3) injetividade: Σ_s ≤ Σ_{v∈V} Σ_{b∈G}
  have hinjsum : ∑ s, (if Ds s ≠ 0 then ‖Φ (π s) (ζ s)‖ ^ 2 else 0) ≤
      ∑ v ∈ V, ∑ b ∈ G, ‖Φ v b‖ ^ 2 := by
    rw [← Finset.sum_product']
    rw [← Finset.sum_filter]
    have himg : ∀ s ∈ Finset.univ.filter (fun s => Ds s ≠ 0), (π s, ζ s) ∈ V ×ˢ G := by
      intro s hs
      obtain ⟨h1, h2⟩ := hsS s (Finset.mem_filter.mp hs).2
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    calc ∑ s ∈ Finset.univ.filter (fun s => Ds s ≠ 0), ‖Φ (π s) (ζ s)‖ ^ 2
        = ∑ y ∈ (Finset.univ.filter (fun s => Ds s ≠ 0)).image (fun s => (π s, ζ s)),
            ‖Φ y.1 y.2‖ ^ 2 := by
          rw [Finset.sum_image]
          intro s _ s' _ h
          exact hinj s s' (congrArg Prod.fst h) (congrArg Prod.snd h)
      _ ≤ ∑ y ∈ V ×ˢ G, ‖Φ y.1 y.2‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
            exact himg s hs
          · intro y _ _; positivity
  -- (4) Fourier
  have hfour := reducao_fourier_fs V hS c n G F hΛ f
  -- (5) ‖f‖² ≤ Dm²·Σ m|u|²
  have hfnorm : ∑ v' ∈ V, ∑ a ∈ F, ‖f v' a‖ ^ 2 ≤ Dm ^ 2 * ∑ s, m s * ‖u s‖ ^ 2 := by
    have hcada : ∀ v' a, ‖f v' a‖ ^ 2 ≤
        ∑ s' ∈ Finset.univ.filter (fun s' => π s' = v' ∧ ζ s' = a), Dm ^ 2 * (m s' * ‖u s'‖ ^ 2) := by
      intro v' a
      simp only [hf]
      rcases Finset.eq_empty_or_nonempty (Finset.univ.filter (fun s' => π s' = v' ∧ ζ s' = a))
        with h0 | ⟨s₀, hs₀⟩
      · rw [h0]; simp
      · have hsing : Finset.univ.filter (fun s' => π s' = v' ∧ ζ s' = a) = {s₀} := by
          ext s'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hs₀).2
          constructor
          · intro ⟨h1', h2'⟩; exact hinj s' s₀ (h1'.trans h1.symm) (h2'.trans h2.symm)
          · intro h; rw [h]; exact ⟨h1, h2⟩
        rw [hsing, Finset.sum_singleton, Finset.sum_singleton, norm_mul, mul_pow]
        simp only [hut]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hm s₀).le]
        have hm0 := hm s₀
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) (hDt s₀) 2
    calc ∑ v' ∈ V, ∑ a ∈ F, ‖f v' a‖ ^ 2
        ≤ ∑ v' ∈ V, ∑ a ∈ F, ∑ s' ∈ Finset.univ.filter (fun s' => π s' = v' ∧ ζ s' = a),
            Dm ^ 2 * (m s' * ‖u s'‖ ^ 2) :=
          Finset.sum_le_sum (fun v' _ => Finset.sum_le_sum (fun a _ => hcada v' a))
      _ ≤ ∑ s', Dm ^ 2 * (m s' * ‖u s'‖ ^ 2) := by
          rw [← Finset.sum_product']
          rw [← Finset.sum_biUnion]
          · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro s' _ _; have := hm s'; positivity
          · intro y _ y' _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro s' h1 h2
            obtain ⟨_, ha1, hb1⟩ := Finset.mem_filter.mp h1
            obtain ⟨_, ha2, hb2⟩ := Finset.mem_filter.mp h2
            exact hne (Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2))
      _ = Dm ^ 2 * ∑ s, m s * ‖u s‖ ^ 2 := by rw [Finset.mul_sum]
  -- montagem
  calc ∑ s, m s * ‖∑ s', K s s' * u s'‖ ^ 2
      ≤ ∑ s, Dm ^ 2 * (if Ds s ≠ 0 then ‖Φ (π s) (ζ s)‖ ^ 2 else 0) :=
        Finset.sum_le_sum (fun s _ => hpt s)
    _ = Dm ^ 2 * ∑ s, (if Ds s ≠ 0 then ‖Φ (π s) (ζ s)‖ ^ 2 else 0) := by rw [Finset.mul_sum]
    _ ≤ Dm ^ 2 * ∑ v ∈ V, ∑ b ∈ G, ‖Φ v b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hinjsum (by positivity)
    _ ≤ Dm ^ 2 * (Λ ^ 2 * ∑ v' ∈ V, ∑ a ∈ F, ‖f v' a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hfour (by positivity)
    _ ≤ Dm ^ 2 * (Λ ^ 2 * (Dm ^ 2 * ∑ s, m s * ‖u s‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hfnorm (by positivity)
    _ = Dm ^ 4 * Λ ^ 2 * ∑ s, m s * ‖u s‖ ^ 2 := by ring

end H1Lichtman

#print axioms H1Lichtman.reducao_fourier_fs
#print axioms H1Lichtman.conversao_fourier
