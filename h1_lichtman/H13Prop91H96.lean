/-
# A Prop. 9.1 com a h96 descarregada   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue" e "precisamos acelerar". Junta `prop91_de_lemaA1_96` (H13Prop91A1)
  com `h96_final` (H13H96Final) em cada escala diádica Dd = 2^e: a hipótese h96 sai do enunciado.

DEFINIÇÕES
  * `Kp R e` = ⌈32·4608·2R·2^e·Y⌉ + 1 (células da escala 2^e);  `e0 R` = k(nA+1) + 2Rk;
  * `Fc96`, `Q96` : as cotas de `famB_cotas` com P = e^{2λmax};  `W96 R` = 513·H_s·∏_i(1 + 2Rk/V_i);
  * `delta96 … e` = #basePts(2^e·Y·M, N)·cotaMomT + cotaV(…)·(K'_e + 1)·W^{2R}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `h96_escala` : (Lema A.1 de LWW com constante C) κ·T_R(2^e) ≤ delta96(e), para todo e.
  * `prop91_h96` : ‖SminPrim‖ ≤ (erro do Lema 9.3) + Σ_{e<E} (V²/2^e)·(ε₉₄(e)
        + (16Bb²·2^e·Y·M(N+1))^{1−1/(2R)}·(Bb²·17(2K_e+1)·delta96(e))^{1/(2R)}).
  * `pot_R_le` : se 0 ≤ δ ≤ X·ρ, então
        (16Bb²X)^{1−1/(2R)}·(Bb²cδ)^{1/(2R)} ≤ 16Bb²X·(cρ/16)^{1/(2R)}.

HIPÓTESES (não provadas aqui)
  * `LemaA1 C` : Lema A.1 de Lü–Wang–Wu (hipótese própria, H13LemaA1).
  * as condições de dados (Hip, HipCaixa, HipSup) e as cotas uniformes da Prop. 9.1.

DE ONDE VÊM AS HIPÓTESES
  * Lü–Wang–Wu, Apêndice A; Lichtman (arXiv 2611.28392) §§9–11.
-/
import H13AssintFerr
import H13Prop91A1
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defs96
variable (O : DadosOp)

/-- O número de células da escala `2^e`: `K'_e = ⌈32·4608·2R·2^e·Y⌉ + 1`. -/
noncomputable def Kp (R e : ℕ) : ℕ := ⌈32 * (4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y)⌉₊ + 1

/-- O expoente `e₀ = k(nA+1) + 2Rk` dos nascimentos. -/
def e0 (R : ℕ) : ℕ := O.J.card * (O.nA + 1) + 2 * R * O.J.card

/-- `Fc` de `famB_cotas` com `P = e^{2λmax}`. -/
noncomputable def Fc96 (lmax : ℝ) : ℝ :=
  (O.nA + 1 : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) + 2 ^ O.J.card * (Real.exp (2 * lmax) ^ O.J.card *
    ((O.nA + 1 : ℝ) ^ (2 * O.J.card) * (Real.exp (2 * lmax) ^ O.J.card) ^ 2))

/-- `Q` de `famB_cotas` com `P = e^{2λmax}`. -/
noncomputable def Q96 (lmax : ℝ) : ℝ :=
  O.Y ^ (1 / 5 : ℝ) * Real.exp (2 * lmax) ^ (O.J.card * O.nA) +
    2 * (Real.exp (2 * lmax) ^ (O.J.card * O.nA) * Real.exp (2 * lmax) ^ O.J.card *
      Real.exp (2 * lmax) ^ O.J.card)

/-- `W = 513·H_s·∏_i (1 + 2Rk/V_i)`. -/
noncomputable def W96 (R : ℕ) : ℝ := 513 * O.HsC * ∏ i : O.J, (1 + (((2 * R) * O.J.card : ℕ) : ℝ) / O.Vi i)

/-- **δ(e) explícito**: o lado direito de `h96_final` na escala `Dd = 2^e`. -/
noncomputable def delta96 (C : ℝ) (R Nt B : ℕ) (Ξ Λ Pmin Δ : ℝ) (r₀ K : ℕ) (lmax : ℝ) (e : ℕ) : ℝ :=
  ((basePts ((2 : ℝ) ^ e * O.Y * O.M) O.N).card : ℝ) * O.cotaMomT R Nt B Ξ Λ Pmin Δ r₀ +
    O.cotaV C (1 / 100) ((2 : ℝ) ^ e) (2 * R) K
      (Real.exp (2 * lmax) ^ O.e0 R) ((Real.exp (2 * lmax) + 1) ^ O.e0 R)
      (O.Fc96 lmax) (O.Q96 lmax) 100 *
      (((O.Kp R e : ℕ) : ℝ) + 1) * O.W96 R ^ (2 * R)

end defs96

/-- **h96 em cada escala diádica**: `κ·T_R(2^e) ≤ delta96(e)`. -/
theorem h96_escala {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {C : ℝ} (hA1 : LemaA1 C) (hC0 : 0 ≤ C)
    {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B)
    (hYM : 2 ≤ O.Y * O.M) (hY1 : 1 ≤ O.Y) (hB2 : 2 ≤ O.N) {K : ℕ} (hK : 0 < K)
    {Nt : ℕ} (hNt : 1 ≤ Nt) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((Nt : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R)
    {lmax : ℝ} (hl0 : 0 ≤ lmax) (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) (e : ℕ) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV ((2 : ℝ) ^ e)) (O.Amat O.bomL ((2 : ℝ) ^ e)) R ≤
      O.delta96 C R Nt B Ξ Λ Pmin Δ r₀ K lmax e := by
  have h2e : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hA2 : 2 ≤ (2 : ℝ) ^ e * O.Y * O.M := by
    have : 0 ≤ O.Y * O.M := by linarith
    nlinarith
  have hKp : 0 < O.Kp R e := Nat.succ_pos _
  have hW : 32 * (4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y) ≤ (O.Kp R e : ℝ) := by
    unfold Kp
    push_cast
    have := Nat.le_ceil (32 * (4608 * ((2 * R : ℕ) : ℝ) * (2 : ℝ) ^ e * O.Y))
    push_cast at this
    linarith
  have h := h96_final H HS hV (cor101_de_lemaA1 hA1 hC0) hC0 (by positivity) hR hB hA2 hY1 hB2 hK
    hNt hΞ hδ hP0 hPmin hΛ hlam hΔ0 hΔ r₀ hr₀ hKp hW hl0 hl
  refine h.trans (le_of_eq ?_)
  unfold delta96 e0 Fc96 Q96 W96
  ring


/-- **Prop. 9.1 de Lichtman com a h96 descarregada** (forma explícita): a hipótese h96 de
`prop91_de_lemaA1_96` é `h96_escala`; δ(e) = `delta96`. -/
theorem prop91_h96 {Bb : ℝ} {K Pp : ℕ} (H : O.toDados.Hip Bb K Pp) (HC : O.HipCaixa)
    (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.wP i p ≤ m) {Ω : ℝ} (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ f ∈ Afam O.α O.x O.J, ∀ g ∈ Afam O.α O.x O.J, ∀ P ∈ O.caixa, ∀ P' ∈ O.caixa,
      ((aProd f * aProd g * P.2 * P'.2).primeFactors.card : ℝ) ≤ Ω)
    {E : ℕ} (hE : ∀ dt ∈ O.Tup O.nA, prodTup dt < 2 ^ E) (Q₀ : ℕ) (hQ₀ : K ^ 3 ≤ Q₀ ^ 4)
    {C : ℝ} (hA1 : LemaA1 C) (hC0 : 0 ≤ C)
    (hA2 : 2 ≤ O.Y * O.M) (hN2 : 2 ≤ O.N)
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    {εb Nb Sb Hs : ℝ} (hεb0 : 0 ≤ εb) (hNb0 : 0 ≤ Nb) (hSb0 : 0 ≤ Sb) (hHs0 : 0 ≤ Hs)
    (hεb : ∀ t ∈ O.Tup (O.nA + 1), O.len1 t + O.len2 t ≤ εb)
    (hNb : ∀ t ∈ O.Tup (O.nA + 1), O.num1 t + O.num2 t ≤ Nb)
    (hSb : ∀ t ∈ O.Tup (O.nA + 1), ∀ g ∈ Afam O.α O.x O.J, (prodTup t : ℝ) * aProd g ≤ Sb)
    (hHs : ∀ g ∈ Afam O.α O.x O.J, ∀ b' : ℕ,
      ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖Hmin O.L O.A₀ O.Y k (aProd g) b'‖ ≤ Hs)
    {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B) (hY1 : 1 ≤ O.Y) {Kc : ℕ} (hKc : 0 < Kc)
    {Nt : ℕ} (hNt : 1 ≤ Nt) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((Nt : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, O.nuP p ≤ Δ)
    (r₀ : ℕ) (hr₀ : r₀ ≤ R)
    {lmax : ℝ} (hl0 : 0 ≤ lmax) (hl : ∀ j ∈ O.J, lam O.α O.x j ≤ lmax) :
    ‖O.SminPrim‖
      ≤ O.J.card * (O.nA * Ω * m + (O.nA : ℝ) ^ 2 * m) * ((⌊4 * O.Y⌋₊ : ℝ) ^ 2 *
          (Bb ^ 2 * (4 * (((K : ℝ) + 2) / O.Y * (1 + Real.log Q₀) ^ 3 +
            2 * Q₀ * (1 + Real.log Q₀) ^ 2))
          + Bb ^ 2 * (16 * O.L ^ (3 * O.A₀) / O.Y) * (19 * ((K : ℝ) * (1 + Real.log K) ^ 3))))
        + ∑ e ∈ Finset.range E, O.V ^ 2 / 2 ^ e *
          (2 * Bb ^ 2 * (Hs * (33 * 15 * (6 / Real.pi ^ 2) * ((2 : ℝ) ^ e * O.Y * O.M * O.N) * εb
            + ((2 * ⌈18 * (2 : ℝ) ^ e * O.Y⌉ + 17 : ℤ) : ℝ) *
              (C * ((2 : ℝ) ^ e * O.Y * O.M) * O.N * Sb ^ 5 *
                (min ((2 : ℝ) ^ e * O.Y * O.M) O.N) ^ (-(1 / 100 : ℝ))) * Nb *
              ((O.V ^ (O.nA + 1))⁻¹ * (O.Tup (O.nA + 1)).card *
                ((Afam O.α O.x O.J).card / O.V))))
          + (16 * Bb ^ 2 * ((2 : ℝ) ^ e * O.Y * O.M) * (O.N + 1)) ^ (1 - 1 / (2 * (R : ℝ))) *
          (Bb ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * (2 : ℝ) ^ e * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
            O.delta96 C R Nt B Ξ Λ Pmin Δ r₀ Kc lmax e) ^ (1 / (2 * (R : ℝ)))) :=
  prop91_de_lemaA1_96 H HC HS hV hm0 hm hΩ0 hΩ hE Q₀ hQ₀ hA1 hC0 hA2 hN2 hδ₁ hδ₂
    hεb0 hNb0 hSb0 hHs0 hεb hNb hSb hHs hR _
    (fun e _ => h96_escala H HS hV hA1 hC0 hR hB hA2 hY1 hN2 hKc hNt hΞ hδ hP0 hPmin hΛ hlam
      hΔ0 hΔ r₀ hr₀ hl0 hl e)

end DadosOp

/-- **A álgebra das potências 1/(2R)**: se `0 ≤ δ ≤ X·ρ` (X, ρ, c ≥ 0, R ≥ 1),
`(16·Bb²·X)^{1−1/(2R)}·(Bb²·c·δ)^{1/(2R)} ≤ 16·Bb²·X·(c·ρ/16)^{1/(2R)}`. -/
theorem pot_R_le {Bb X c δ ρ : ℝ} {R : ℕ} (hR : 1 ≤ R) (hX : 0 ≤ X) (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ X * ρ) :
    (16 * Bb ^ 2 * X) ^ (1 - 1 / (2 * (R : ℝ))) * (Bb ^ 2 * c * δ) ^ (1 / (2 * (R : ℝ)))
      ≤ 16 * Bb ^ 2 * X * (c * ρ / 16) ^ (1 / (2 * (R : ℝ))) := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set u := 1 / (2 * (R : ℝ)) with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u < 1 := by
    rw [hu, div_lt_one (by positivity)]; linarith
  set a := 16 * Bb ^ 2 * X with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb : Bb ^ 2 * c * δ ≤ a * (c * ρ / 16) := by
    rw [ha]
    have : Bb ^ 2 * c * δ ≤ Bb ^ 2 * c * (X * ρ) :=
      mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this]
  have hb0 : 0 ≤ Bb ^ 2 * c * δ := by positivity
  have h1 : (Bb ^ 2 * c * δ) ^ u ≤ (a * (c * ρ / 16)) ^ u :=
    Real.rpow_le_rpow hb0 hb hu0.le
  have h2 : (a * (c * ρ / 16)) ^ u = a ^ u * (c * ρ / 16) ^ u :=
    Real.mul_rpow ha0 (by positivity)
  rcases ha0.lt_or_eq with hapos | hazero
  · have h3 : a ^ (1 - u) * a ^ u = a := by
      rw [← Real.rpow_add hapos]; simp
    calc a ^ (1 - u) * (Bb ^ 2 * c * δ) ^ u ≤ a ^ (1 - u) * (a ^ u * (c * ρ / 16) ^ u) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0 _)
      _ = (a ^ (1 - u) * a ^ u) * (c * ρ / 16) ^ u := by ring
      _ = a * (c * ρ / 16) ^ u := by rw [h3]
  · rw [← hazero, Real.zero_rpow (by linarith)]
    simp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.h96_escala
#print axioms H1Lichtman.DadosOp.prop91_h96
#print axioms H1Lichtman.pot_R_le
