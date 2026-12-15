/-
# BV para μ, parte 4: condutores pequenos (desdobramento, Siegel–Walfisz, Rankin)   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Quarto passo: a soma sobre caracteres primitivos de condutor d ≤ (log x)^{2A+20}.

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `exists_sw_prim` : para A' > 0 existem C, c > 0 com ‖Σ_{n≤z} μ(n)χ(n)‖ ≤ C·z·e^{−c√log z}
      para z ≥ 3, χ primitivo módulo d, 1 ≤ d ≤ (log z)^{A'} (inclusive d = 1).
  * `Ts_small_pt` : com essa cota, x^{1/16} ≥ 3, τ(s) ≤ x^{1/8}, d ≤ (log x^{1/16})^{A'},
      0 ≤ y ≤ x ⟹ ‖Ts s χ y‖ ≤ C·x·(1 + log x)·e^{−(c/4)√log x} + x^{13/16}.
  * `exists_small_conductor_Ts_sup_le` : para todo A > 0 existem X₄ ≥ e²⁰ e C > 0 tais que, para
      x ≥ X₄, s ≠ 0 com τ(s) ≤ x^{1/8},
      Σ_{1≤d≤(log x)^{2A+20}} φ(d)⁻¹ Σ_{χ primitivo mod d} sup_{y∈[2,x]} ‖Ts s χ y‖
        ≤ C·x/(log x)^{A+2}.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * Siegel–Walfisz para μ: `ArithmeticFunction.exists_moebiusTwistSum_exp_bound` e
    `exists_moebiusCoprime_exp_bound` (PaperLib, MoebiusAsymptotics/SiegelWalfisz, commit 73c76b4).
  * O desdobramento `norm_Ts_le_desdobra` e Rankin `card_lisos_le` são de HBVBase.
-/
import HBVBase
import HBVTipoII
import PaperLib.NumberTheory.MoebiusAsymptotics.SiegelWalfisz
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction

namespace BVMu

/-- Um caráter primitivo módulo `d ≥ 2` não é o trivial. -/
lemma ne_one_of_isPrimitive {d : ℕ} (hd : 2 ≤ d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  have : NeZero d := ⟨by omega⟩
  intro h
  have h1 : χ.conductor = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mp h
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

/-- Módulo 1 a soma torcida é a soma de Mertens. -/
lemma moebiusTwistSum_one (χ : DirichletCharacter ℂ 1) (z : ℝ) :
    moebiusTwistSum 1 χ z =
      ((∑ n ∈ Finset.Icc 1 ⌊z⌋₊, if Nat.Coprime n 1 then (moebius n : ℝ) else 0 : ℝ) : ℂ) := by
  rw [moebiusTwistSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h1, map_one, mul_one, ite_eq_left (Nat.coprime_one_right n)]
  push_cast; rfl

/-- **Siegel–Walfisz para μχ, χ primitivo** (inclusive o módulo 1). -/
lemma exists_sw_prim (A' : ℝ) (hA' : 0 < A') :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ z : ℝ, 3 ≤ z → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (Real.log z) ^ A' →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖moebiusTwistSum d χ z‖ ≤ C * z * Real.exp (-c * Real.sqrt (Real.log z)) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := exists_moebiusTwistSum_exp_bound A' hA'
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := exists_moebiusCoprime_exp_bound A' hA'
  refine ⟨max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂,
    fun z hz d hd hdz χ hχ => ?_⟩
  have hz0 : 0 ≤ z := by linarith
  have hexp_mono : ∀ c' : ℝ, min c₁ c₂ ≤ c' →
      Real.exp (-c' * Real.sqrt (Real.log z)) ≤
        Real.exp (-(min c₁ c₂) * Real.sqrt (Real.log z)) := fun c' hc' => by
    apply Real.exp_le_exp.mpr
    have := Real.sqrt_nonneg (Real.log z)
    nlinarith
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    have : NeZero 1 := ⟨one_ne_zero⟩
    have h := h₂ z hz 1 (by simpa using hdz)
    rw [moebiusTwistSum_one, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ C₂ * z * Real.exp (-c₂ * Real.sqrt (Real.log z)) := h
      _ ≤ max C₁ C₂ * z * Real.exp (-(min c₁ c₂) * Real.sqrt (Real.log z)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hz0)
            (hexp_mono c₂ (min_le_right _ _)) (by positivity) (by positivity)
  · have : NeZero d := ⟨by omega⟩
    have h := h₁ z hz d hdz χ (ne_one_of_isPrimitive hd2 hχ)
    calc _ ≤ C₁ * z * Real.exp (-c₁ * Real.sqrt (Real.log z)) := h
      _ ≤ max C₁ C₂ * z * Real.exp (-(min c₁ c₂) * Real.sqrt (Real.log z)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hz0)
            (hexp_mono c₁ (min_le_left _ _)) (by positivity) (by positivity)

/-- `Ts` só depende de `⌊y⌋`. -/
lemma Ts_floor (s : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (y : ℝ) :
    Ts s χ y = Ts s χ (⌊y⌋₊ : ℝ) := by
  unfold Ts; rw [Nat.floor_natCast]

/-- Cota pontual para condutor pequeno: para `x` grande, `d ≤ (log x)^{2A+20}`, `χ` primitivo,
`τ(s) ≤ x^{1/8}` e `y ≤ x`,
`‖Ts s χ y‖ ≤ C·x·(1 + log x)·e^{-(c/4)√log x} + x^{13/16}`. -/
lemma Ts_small_pt {A' C c : ℝ} (hA' : 0 ≤ A') (hC : 0 < C) (hc : 0 < c)
    (hsw : ∀ z : ℝ, 3 ≤ z → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (Real.log z) ^ A' →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖moebiusTwistSum d χ z‖ ≤ C * z * Real.exp (-c * Real.sqrt (Real.log z)))
    {x : ℝ} (hx3 : 3 ≤ x ^ (1 / 16 : ℝ)) (hx1 : 1 ≤ x)
    {s : ℕ} (hs : s ≠ 0) (hτ : (s.divisors.card : ℝ) ≤ x ^ (1 / 8 : ℝ))
    {d : ℕ} (hd1 : 1 ≤ d) (hdlog : (d : ℝ) ≤ (Real.log (x ^ (1 / 16 : ℝ))) ^ A')
    {χ : DirichletCharacter ℂ d} (hχ : χ.IsPrimitive) {y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) :
    ‖Ts s χ y‖ ≤ C * x * (1 + Real.log x) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) +
      x ^ (13 / 16 : ℝ) := by
  have hx0 : 0 < x := by linarith
  set w : ℝ := x ^ (1 / 16 : ℝ) with hw
  set N : ℕ := ⌊y⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := (Nat.floor_le hy0).trans hyx
  rw [Ts_floor]
  refine (norm_Ts_le_desdobra hs χ N).trans ?_
  set F := (Icc 1 N).filter (fun a => a.primeFactors ⊆ s.primeFactors) with hF
  -- divide em `N/a ≥ w` e `N/a < w`
  rw [← Finset.sum_filter_add_sum_filter_not F (fun a => w ≤ ((N / a : ℕ) : ℝ))]
  have hlogw : Real.log w = (1 / 16) * Real.log x := by
    rw [hw, Real.log_rpow hx0]
  have hpart1 : ∑ a ∈ F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)),
      ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖ ≤
      C * x * (1 + Real.log x) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by
    have hpt : ∀ a ∈ F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)),
        ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖ ≤
          C * (x * (a : ℝ)⁻¹) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by
      intro a ha
      have ha' := mem_filter.mp ha
      have haF := mem_filter.mp ha'.1
      have ha1 : 1 ≤ a := (mem_Icc.mp haF.1).1
      have hza : w ≤ ((N / a : ℕ) : ℝ) := ha'.2
      have hz3 : (3 : ℝ) ≤ ((N / a : ℕ) : ℝ) := hx3.trans hza
      have hz0 : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by linarith
      have hw0 : 0 < w := by linarith
      have hlogz : (1 / 16) * Real.log x ≤ Real.log ((N / a : ℕ) : ℝ) := by
        rw [← hlogw]; exact Real.log_le_log hw0 hza
      have hdz : (d : ℝ) ≤ (Real.log ((N / a : ℕ) : ℝ)) ^ A' := by
        exact hdlog.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log hw0 hza) hA')
      have h := hsw _ hz3 d hd1 hdz χ hχ
      have hNa : ((N / a : ℕ) : ℝ) ≤ x * (a : ℝ)⁻¹ := by
        have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
        calc ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := Nat.cast_div_le
          _ ≤ x / a := div_le_div_of_nonneg_right hNx ha0.le
          _ = x * (a : ℝ)⁻¹ := div_eq_mul_inv _ _
      have hexp : Real.exp (-c * Real.sqrt (Real.log ((N / a : ℕ) : ℝ))) ≤
          Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by
        apply Real.exp_le_exp.mpr
        have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hs1 : Real.sqrt ((1 / 16) * Real.log x) = (1 / 4) * Real.sqrt (Real.log x) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 16 : ℝ) = 1 / 4 by
            rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num]
            exact Real.sqrt_sq (by norm_num)]
        have hs2 : Real.sqrt ((1 / 16) * Real.log x) ≤
            Real.sqrt (Real.log ((N / a : ℕ) : ℝ)) := Real.sqrt_le_sqrt hlogz
        nlinarith
      calc ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖
          ≤ C * ((N / a : ℕ) : ℝ) * Real.exp (-c * Real.sqrt (Real.log ((N / a : ℕ) : ℝ))) := h
        _ ≤ C * (x * (a : ℝ)⁻¹) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNa hC.le) hexp (by positivity)
              (by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hH : ∑ a ∈ F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)), (a : ℝ)⁻¹ ≤ 1 + Real.log x := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · have hemp : F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)) = ∅ := by
          rw [hF, hN0]; simp
        rw [hemp, Finset.sum_empty]
        linarith [Real.log_nonneg hx1]
      · calc ∑ a ∈ F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)), (a : ℝ)⁻¹
            ≤ ∑ a ∈ Icc 1 N, (a : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
                fun _ _ _ => by positivity
          _ ≤ Real.log N + 1 := Nat.sum_Icc_inv_le_log_add_one hNpos
          _ ≤ 1 + Real.log x := by
              have := Real.log_le_log (by exact_mod_cast hNpos) hNx
              linarith
    calc C * (x * ∑ a ∈ F.filter (fun a => w ≤ ((N / a : ℕ) : ℝ)), (a : ℝ)⁻¹) *
          Real.exp (-(c / 4) * Real.sqrt (Real.log x))
        ≤ C * (x * (1 + Real.log x)) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by
          gcongr
      _ = C * x * (1 + Real.log x) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) := by ring
  have hpart2 : ∑ a ∈ F.filter (fun a => ¬ w ≤ ((N / a : ℕ) : ℝ)),
      ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖ ≤ x ^ (13 / 16 : ℝ) := by
    have hpt : ∀ a ∈ F.filter (fun a => ¬ w ≤ ((N / a : ℕ) : ℝ)),
        ‖moebiusTwistSum d χ ((N / a : ℕ) : ℝ)‖ ≤ w := fun a ha => by
      have h := (mem_filter.mp ha).2
      exact (norm_moebiusTwistSum_le_self d χ (Nat.cast_nonneg _)).trans (not_le.mp h).le
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((F.filter (fun a => ¬ w ≤ ((N / a : ℕ) : ℝ))).card : ℝ) ≤
        Real.sqrt x * x ^ (1 / 4 : ℝ) := by
      have h1 : ((F.filter (fun a => ¬ w ≤ ((N / a : ℕ) : ℝ))).card : ℝ) ≤ F.card :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have h2 := card_lisos_le s N
      have h3 := four_pow_le_card_divisors_sq hs
      have h4 : (s.divisors.card : ℝ) ^ 2 ≤ x ^ (1 / 4 : ℝ) := by
        calc (s.divisors.card : ℝ) ^ 2 ≤ (x ^ (1 / 8 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2
          _ = x ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc _ ≤ (F.card : ℝ) := h1
        _ ≤ Real.sqrt N * 4 ^ s.primeFactors.card := h2
        _ ≤ Real.sqrt x * x ^ (1 / 4 : ℝ) :=
            mul_le_mul (Real.sqrt_le_sqrt hNx) (h3.trans h4) (by positivity)
              (Real.sqrt_nonneg _)
    calc ((F.filter (fun a => ¬ w ≤ ((N / a : ℕ) : ℝ))).card : ℝ) * w
        ≤ (Real.sqrt x * x ^ (1 / 4 : ℝ)) * x ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = x ^ (13 / 16 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  exact add_le_add hpart1 hpart2

/-- Aritmética final do condutor pequeno. -/
lemma arith_small {L x C K E A : ℝ} (hL : 1 ≤ L) (hx : 0 < x) (hC : 0 < C) (hE : 0 ≤ E)
    (hK : L ^ (3 * A + 24) * E ≤ K) (hT : L ^ (3 * A + 22) ≤ x ^ (3 / 16 : ℝ)) :
    L ^ (2 * A + 20) * (C * x * (1 + L) * E + x ^ (13 / 16 : ℝ)) ≤
      (2 * C * K + 1) * x / L ^ (A + 2) := by
  have hL0 : 0 < L := by linarith
  have hpos : 0 < L ^ (A + 2) := Real.rpow_pos_of_pos hL0 _
  rw [le_div_iff₀ hpos]
  have e1 : L ^ (2 * A + 20) * L ^ (A + 2) = L ^ (3 * A + 22) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have e2 : L ^ (3 * A + 24) = L ^ (3 * A + 22) * L ^ (2 : ℝ) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hL2 : 1 + L ≤ 2 * L ^ (2 : ℝ) := by
    rw [Real.rpow_two]; nlinarith
  have h22 : 0 ≤ L ^ (3 * A + 22) := (Real.rpow_pos_of_pos hL0 _).le
  have h1 : L ^ (3 * A + 22) * (C * x * (1 + L) * E) ≤ 2 * C * K * x := by
    calc L ^ (3 * A + 22) * (C * x * (1 + L) * E)
        ≤ L ^ (3 * A + 22) * (C * x * (2 * L ^ (2 : ℝ)) * E) := by gcongr
      _ = 2 * C * x * (L ^ (3 * A + 24) * E) := by rw [e2]; ring
      _ ≤ 2 * C * x * K := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 2 * C * K * x := by ring
  have h2 : L ^ (3 * A + 22) * x ^ (13 / 16 : ℝ) ≤ x := by
    calc L ^ (3 * A + 22) * x ^ (13 / 16 : ℝ) ≤ x ^ (3 / 16 : ℝ) * x ^ (13 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = x := by rw [← Real.rpow_add hx]; norm_num
  calc L ^ (2 * A + 20) * (C * x * (1 + L) * E + x ^ (13 / 16 : ℝ)) * L ^ (A + 2)
      = L ^ (3 * A + 22) * (C * x * (1 + L) * E) + L ^ (3 * A + 22) * x ^ (13 / 16 : ℝ) := by
        rw [← e1]; ring
    _ ≤ 2 * C * K * x + x := add_le_add h1 h2
    _ = (2 * C * K + 1) * x := by ring

/-- `(log x)^{2A+20} ≤ (log x^{1/16})^{4A+40}` quando `log x ≥ 256`. -/
lemma log_pow_le_log_rpow {x A : ℝ} (hA : 0 < A) (hx : 0 < x) (hL : 256 ≤ Real.log x) :
    (Real.log x) ^ (2 * A + 20) ≤ (Real.log (x ^ (1 / 16 : ℝ))) ^ (4 * A + 40) := by
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  rw [Real.log_rpow hx]
  have h1 : L ≤ L ^ 2 / 256 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have h2 : L ^ (2 * A + 20) ≤ (L ^ 2 / 256) ^ (2 * A + 20) :=
    Real.rpow_le_rpow hL0.le h1 (by positivity)
  have h3 : (1 / 16 * L) ^ (4 * A + 40) = (L ^ 2 / 256) ^ (2 * A + 20) := by
    rw [show (4 * A + 40) = (2 : ℝ) * (2 * A + 20) by ring,
      Real.rpow_mul (by positivity), Real.rpow_two]
    congr 1; ring
  rw [h3]; exact h2

/-- **Condutores pequenos**: para todo `A > 0` existem `X₄, C` tais que, para `x ≥ X₄`, `s ≠ 0`
com `τ(s) ≤ x^{1/8}`,
`Σ_{d ≤ (log x)^{2A+20}} φ(d)⁻¹ Σ_{χ primitivo mod d} sup_{y∈[2,x]} ‖Ts s χ y‖ ≤ C·x/(log x)^{A+2}`. -/
theorem exists_small_conductor_Ts_sup_le (A : ℝ) (hA : 0 < A) :
    ∃ X₄ C_sm : ℝ, Real.exp 20 ≤ X₄ ∧ 0 < C_sm ∧ ∀ x : ℝ, X₄ ≤ x →
      ∀ s : ℕ, s ≠ 0 → (s.divisors.card : ℝ) ≤ x ^ (1 / 8 : ℝ) →
      (∑ d ∈ Finset.Icc 1 ⌊(Real.log x) ^ (2 * A + 20)⌋₊, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x)) ≤
        C_sm * x / (Real.log x) ^ (A + 2) := by
  obtain ⟨C, c, hC, hc, hsw⟩ := exists_sw_prim (4 * A + 40) (by positivity)
  obtain ⟨K, hK, hKb⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c / 4) (3 * A + 24)
      (by positivity)
  obtain ⟨Xa, hXa, hXab⟩ := Real.exists_threshold_rpow_log_le (3 * A + 22) (3 / 16) (by norm_num)
  refine ⟨max Xa (max (Real.exp 256) (3 ^ 16)), 2 * C * K + 1, le_max_of_le_left hXa,
    by positivity, fun x hx s hs hτ => ?_⟩
  have hxXa : Xa ≤ x := (le_max_left _ _).trans hx
  have hx256 : Real.exp 256 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx316 : (3 : ℝ) ^ 16 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := (Real.exp_pos 256).trans_le hx256
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (256 : ℝ); linarith
  have hL256 : 256 ≤ Real.log x := by
    rw [← Real.log_exp 256]; exact Real.log_le_log (Real.exp_pos _) hx256
  have hx3 : 3 ≤ x ^ (1 / 16 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hx316 (by norm_num : (0 : ℝ) ≤ 1 / 16)
    have h3 : ((3 : ℝ) ^ 16) ^ (1 / 16 : ℝ) = 3 := by
      rw [show (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rwa [h3] at h
  set P₀ : ℝ := (Real.log x) ^ (2 * A + 20) with hP₀
  set B : ℝ := C * x * (1 + Real.log x) * Real.exp (-(c / 4) * Real.sqrt (Real.log x)) +
    x ^ (13 / 16 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hd_pt : ∀ d ∈ Finset.Icc 1 ⌊P₀⌋₊,
      ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x) ≤ B := by
    intro d hd χ hχ
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdP : (d : ℝ) ≤ P₀ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
    have hdlog : (d : ℝ) ≤ (Real.log (x ^ (1 / 16 : ℝ))) ^ (4 * A + 40) :=
      hdP.trans (log_pow_le_log_rpow hA hx0 hL256)
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    refine csSup_le ((Set.nonempty_Icc.mpr (by linarith : (2 : ℝ) ≤ x)).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    exact Ts_small_pt (by positivity) hC hc hsw hx3 hx1 hs hτ hd1 hdlog hprim (by linarith) hyx
  have hsum : (∑ d ∈ Finset.Icc 1 ⌊P₀⌋₊, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x)) ≤ P₀ * B := by
    calc _ ≤ ∑ _d ∈ Finset.Icc 1 ⌊P₀⌋₊, B := Finset.sum_le_sum fun d hd => by
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          calc (d.totient : ℝ)⁻¹ * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive, sSup ((fun y ↦ ‖Ts s χ y‖) '' Set.Icc 2 x)
              ≤ (d.totient : ℝ)⁻¹ * ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive, B :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hd_pt d hd)) (by positivity)
            _ = ((d.totient : ℝ)⁻¹ * (((Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                  DirichletCharacter.IsPrimitive).card : ℝ)) * B := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 * B := mul_le_mul_of_nonneg_right
                (Chebyshev.inv_totient_mul_card_primitive_le_one hd1) hB0
            _ = B := one_mul B
      _ = (⌊P₀⌋₊ : ℝ) * B := by simp
      _ ≤ P₀ * B := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hB0
  refine hsum.trans ?_
  have hL1 : 1 ≤ Real.log x := by linarith
  have hx3' : (3 : ℝ) ≤ x := by
    have : (3 : ℝ) ≤ 3 ^ 16 := by norm_num
    linarith
  exact arith_small hL1 hx0 hC (Real.exp_pos _).le (hKb x hx3') (hXab x hxXa)

end BVMu

#print axioms BVMu.exists_sw_prim
#print axioms BVMu.Ts_small_pt
#print axioms BVMu.exists_small_conductor_Ts_sup_le
