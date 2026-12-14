/-
# A Corolário 10.1 de Lichtman (contagem com retas prescritas) e a sobreposição das janelas em r
#   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Primeira peça do §10 de Lichtman (arXiv 2611.28392): o
  enunciado da Corolário 10.1 (equidistribuição em classes de congruência) como hipótese, e a conta
  elementar de sobreposição que a média de uma aresta usa.

DEFINIÇÕES
  x0V v          = x₀ ∈ [0, x) com y·x₀ ≡ 1 (mod x)  (então r_v = x₀/x).
  contaCor A B₀ ps u a₁ b₁ a₂ b₂ a₃ b₃
                 = #{(x, y) primitivos : x/A ∈ [a₁, b₁], y/B₀ ∈ [a₂, b₂], r_v ∈ [a₃, b₃],
                     p | x·u_p,1 + x₀·u_p,2 para todo p ∈ ps}.
                   Para u_p ≢ 0 (mod p), a última condição é ℓ_p(v₀) = F_p·u_p (Lichtman §10.1: p | x_v
                   ⟺ x·w₁ + x₀·w₂ ≡ 0, ℓ_p(v₀) = redução de Z(−x₀, x)).
  Cor101 C θ     : para A, B₀ ≥ 2, ps conjunto finito de primos, u_p ≢ 0 (mod p), I₁, I₂ ⊆ [1, 16],
                   I₃ ⊆ [0, 1]:
                   |contaCor − A·B₀·|I₁||I₂||I₃|·(6/π²)·∏_{p∈ps} 1/(p+1)| ≤ C·A·B₀·(∏_{p∈ps} p)^5·min(A,B₀)^{−θ}
                   (Lichtman (10.2), com S = ∏_{p∈ps} p e θ = 1/1000).
  intW w₁ w₂     = o intervalo de r em que 1/16 ≤ w₁ + r·w₂ ≤ 16 (a condição x' = x·τ(w) na caixa).
  lenW a b w₁ w₂ = o comprimento de [a, b] ∩ [0, 1] ∩ intW w₁ w₂ (parte positiva).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `x0V_lt`, `x0V_inv` : 0 ≤ x₀ < x e x | y·x₀ − 1  (x ≥ 1, mdc(x, y) = 1).
  * `cor101_le` : a cota superior que sai de `Cor101`.
  * `intW_de_tau`, `tau_de_intW` : para r ∈ [0, 1], 1/16 ≤ w₁ + r·w₂ ≤ 16 ⟺ r ∈ intW w₁ w₂.
  * `soma_sobreposicao` : Σ_{w₁ ∈ W} lenW a b w₁ w₂ ≤ 33·(b − a), para todo W ⊆ ℤ finito e a ≤ b.

HIPÓTESES (não provadas aqui)
  * nenhuma; `Cor101` é uma definição (a hipótese é usada nos arquivos seguintes).

DE ONDE VÊM AS HIPÓTESES
  * `Cor101` é a Corolário 10.1 de Lichtman; ela sai do Lema A.1 de Lü–Wang–Wu (arXiv 2610.20242,
    Apêndice A: contagem de (u, v) primitivos com a completação g ≡ g₀ (mod S)) somado sobre as
    p(p−1) classes de SL₂(F_p) com a reta prescrita, para cada p | S (Lichtman, prova da Cor. 10.1).
-/
import H13Teste917
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. A inversa modular -/

/-- `x₀ = y^{−1} mod x`, `0 ≤ x₀ < x`. -/
noncomputable def x0V (v : ℕ × ℕ) : ℕ := ((v.2 : ZMod v.1)⁻¹).val

theorem rV_eq (v : ℕ × ℕ) : rV v = (x0V v : ℝ) / v.1 := rfl

theorem x0V_lt {v : ℕ × ℕ} (hx : 1 ≤ v.1) : x0V v < v.1 := by
  have : NeZero v.1 := ⟨by omega⟩
  exact ZMod.val_lt _

/-- `x | y·x₀ − 1`. -/
theorem x0V_inv {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    (v.1 : ℤ) ∣ (v.2 : ℤ) * (x0V v : ℤ) - 1 := by
  have : NeZero v.1 := ⟨by omega⟩
  unfold x0V
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one v.2 hcop.symm, sub_self]

/-! ## 2. A contagem e a hipótese -/

open Classical in
/-- `#{(x, y) primitivos na caixa, r_v ∈ [a₃, b₃], com as retas prescritas em ps}`. -/
noncomputable def contaCor (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ)
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊16 * A⌋₊ ×ˢ Finset.Icc 1 ⌊16 * B₀⌋₊).filter (fun v : ℕ × ℕ =>
    Nat.Coprime v.1 v.2 ∧ a₁ ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b₁ ∧ a₂ ≤ (v.2 : ℝ) / B₀ ∧
    (v.2 : ℝ) / B₀ ≤ b₂ ∧ a₃ ≤ rV v ∧ rV v ≤ b₃ ∧
    ∀ p ∈ ps, (p : ℤ) ∣ (v.1 : ℤ) * (u p).1 + (x0V v : ℤ) * (u p).2)).card

/-- **Corolário 10.1 de Lichtman** (equidistribuição em classes de congruência), como proposição. -/
def Cor101 (C θ : ℝ) : Prop :=
  ∀ (A B₀ : ℝ), 2 ≤ A → 2 ≤ B₀ → ∀ (ps : Finset ℕ), (∀ p ∈ ps, p.Prime) →
    ∀ (u : ℕ → ℤ × ℤ), (∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2)) →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ), 1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
      0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
      |(contaCor A B₀ ps u a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) -
          A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) *
            ∏ p ∈ ps, (1 / ((p : ℝ) + 1))|
        ≤ C * A * B₀ * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A B₀) ^ (-θ)

/-- A cota superior que sai da Corolário 10.1. -/
theorem cor101_le {C θ : ℝ} (hC : Cor101 C θ) {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀)
    {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) {u : ℕ → ℤ × ℤ}
    (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2))
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : 1 ≤ a₁) (h2 : a₁ ≤ b₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂)
    (h5 : a₂ ≤ b₂) (h6 : b₂ ≤ 16) (h7 : 0 ≤ a₃) (h8 : a₃ ≤ b₃) (h9 : b₃ ≤ 1) :
    (contaCor A B₀ ps u a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
      ≤ A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) *
          ∏ p ∈ ps, (1 / ((p : ℝ) + 1))
        + C * A * B₀ * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A B₀) ^ (-θ) := by
  have h := hC A B₀ hA hB ps hps u hu a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3 h4 h5 h6 h7 h8 h9
  have := (abs_sub_le_iff.mp h).1
  linarith

/-! ## 3. A janela em r e a sobreposição -/

/-- O intervalo de `r` em que `1/16 ≤ w₁ + r·w₂ ≤ 16`. -/
noncomputable def intW (w₁ w₂ : ℤ) : ℝ × ℝ :=
  if w₂ = 0 then (if 1 ≤ w₁ ∧ w₁ ≤ 16 then ((0 : ℝ), (1 : ℝ)) else (1, 0))
  else (min ((1 / 16 - (w₁ : ℝ)) / w₂) ((16 - (w₁ : ℝ)) / w₂),
        max ((1 / 16 - (w₁ : ℝ)) / w₂) ((16 - (w₁ : ℝ)) / w₂))

/-- Extremos de `[a, b] ∩ [0, 1] ∩ intW`. -/
noncomputable def loW (a : ℝ) (w₁ w₂ : ℤ) : ℝ := max (max a 0) (intW w₁ w₂).1

noncomputable def hiW (b : ℝ) (w₁ w₂ : ℤ) : ℝ := min (min b 1) (intW w₁ w₂).2

/-- O comprimento (parte positiva) de `[a, b] ∩ [0, 1] ∩ intW`. -/
noncomputable def lenW (a b : ℝ) (w₁ w₂ : ℤ) : ℝ := max 0 (hiW b w₁ w₂ - loW a w₁ w₂)

theorem intW_de_tau {w₁ w₂ : ℤ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h1 : 1 / 16 ≤ (w₁ : ℝ) + r * w₂) (h2 : (w₁ : ℝ) + r * w₂ ≤ 16) :
    (intW w₁ w₂).1 ≤ r ∧ r ≤ (intW w₁ w₂).2 := by
  unfold intW
  by_cases h0 : w₂ = 0
  · subst h0
    simp only [Int.cast_zero, mul_zero, add_zero] at h1 h2
    have hw1 : 1 ≤ w₁ := by
      have : (0 : ℝ) < w₁ := by linarith
      have : (0 : ℤ) < w₁ := by exact_mod_cast this
      omega
    have hw2 : w₁ ≤ 16 := by exact_mod_cast h2
    simp only [hw1, hw2, and_self, ↓reduceIte]
    exact ⟨hr0, hr1⟩
  · rw [if_neg h0]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hw : (w₂ : ℝ) < 0 := by exact_mod_cast hneg
      constructor
      · refine (min_le_right _ _).trans ?_
        rw [div_le_iff_of_neg hw]; linarith
      · refine le_trans ?_ (le_max_left _ _)
        rw [le_div_iff_of_neg hw]; linarith
    · have hw : (0 : ℝ) < w₂ := by exact_mod_cast hpos
      constructor
      · refine (min_le_left _ _).trans ?_
        rw [div_le_iff₀ hw]; linarith
      · refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ hw]; linarith

theorem tau_de_intW {w₁ w₂ : ℤ} (h0 : w₂ ≠ 0) {r : ℝ}
    (h1 : (intW w₁ w₂).1 ≤ r) (h2 : r ≤ (intW w₁ w₂).2) :
    1 / 16 ≤ (w₁ : ℝ) + r * w₂ ∧ (w₁ : ℝ) + r * w₂ ≤ 16 := by
  unfold intW at h1 h2
  rw [if_neg h0] at h1 h2
  simp only at h1 h2
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hw : (w₂ : ℝ) < 0 := by exact_mod_cast hneg
    have hle : (1 / 16 - (w₁ : ℝ)) / w₂ ≥ (16 - (w₁ : ℝ)) / w₂ := by
      have e : (16 - (w₁ : ℝ)) / w₂ - (1 / 16 - (w₁ : ℝ)) / w₂ = (255 / 16) / w₂ := by
        field_simp; ring
      have hneg' : (255 / 16 : ℝ) / w₂ < 0 := div_neg_of_pos_of_neg (by norm_num) hw
      linarith
    rw [min_eq_right hle] at h1
    rw [max_eq_left hle] at h2
    constructor
    · rw [le_div_iff_of_neg hw] at h2; linarith
    · rw [div_le_iff_of_neg hw] at h1; linarith
  · have hw : (0 : ℝ) < w₂ := by exact_mod_cast hpos
    have hle : (1 / 16 - (w₁ : ℝ)) / w₂ ≤ (16 - (w₁ : ℝ)) / w₂ := by
      apply div_le_div_of_nonneg_right _ hw.le; linarith
    rw [min_eq_left hle] at h1
    rw [max_eq_right hle] at h2
    constructor
    · rw [div_le_iff₀ hw] at h1; linarith
    · rw [le_div_iff₀ hw] at h2; linarith

theorem largura_intW {w₁ w₂ : ℤ} (h0 : w₂ ≠ 0) :
    (intW w₁ w₂).2 - (intW w₁ w₂).1 = (255 / 16) / |(w₂ : ℝ)| := by
  unfold intW
  rw [if_neg h0]
  simp only
  rw [max_sub_min_eq_abs, ← sub_div, abs_div]
  congr 1
  rw [abs_of_nonneg (by linarith)]
  ring

theorem card_Icc_int_le (m M : ℤ) :
    ((Finset.Icc m M).card : ℝ) ≤ max ((M : ℝ) + 1 - m) 0 := by
  rw [Int.card_Icc]
  rcases le_or_gt 0 (M + 1 - m) with h | h
  · have h1 : ((M + 1 - m).toNat : ℤ) = M + 1 - m := Int.toNat_of_nonneg h
    have h2 : (((M + 1 - m).toNat : ℕ) : ℝ) = (M : ℝ) + 1 - m := by exact_mod_cast h1
    rw [h2]; exact le_max_left _ _
  · have h1 : (M + 1 - m).toNat = 0 := Int.toNat_eq_zero.mpr h.le
    rw [h1]; simp

theorem lenW_nonneg (a b : ℝ) (w₁ w₂ : ℤ) : 0 ≤ lenW a b w₁ w₂ := le_max_left _ _

theorem lenW_le (a b : ℝ) (w₁ w₂ : ℤ) : lenW a b w₁ w₂ ≤ max 0 (b - a) := by
  unfold lenW hiW loW
  apply max_le_max (le_refl 0)
  have h1 : min (min b 1) (intW w₁ w₂).2 ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : a ≤ max (max a 0) (intW w₁ w₂).1 := (le_max_left _ _).trans (le_max_left _ _)
  linarith

/-- **Sobreposição**: `Σ_{w₁ ∈ W} |[a, b] ∩ [0, 1] ∩ intW w₁ w₂| ≤ 33·(b − a)`. -/
theorem soma_sobreposicao (W : Finset ℤ) (w₂ : ℤ) {a b : ℝ} (hab : a ≤ b) :
    ∑ w₁ ∈ W, lenW a b w₁ w₂ ≤ 33 * (b - a) := by
  have hba : 0 ≤ b - a := by linarith
  have hle : ∀ w₁, lenW a b w₁ w₂ ≤ b - a := fun w₁ =>
    (lenW_le a b w₁ w₂).trans (by rw [max_eq_right hba])
  by_cases h0 : w₂ = 0
  · subst h0
    have hz : ∀ w₁ ∈ W, ¬ (1 ≤ w₁ ∧ w₁ ≤ 16) → lenW a b w₁ 0 = 0 := by
      intro w₁ _ hw
      unfold lenW hiW loW intW
      simp only [hw, ↓reduceIte]
      apply max_eq_left
      have e1 : min (min b 1) (0 : ℝ) ≤ 0 := min_le_right _ _
      have e2 : (1 : ℝ) ≤ max (max a 0) 1 := le_max_right _ _
      linarith
    calc ∑ w₁ ∈ W, lenW a b w₁ 0
        = ∑ w₁ ∈ W.filter (fun w₁ => 1 ≤ w₁ ∧ w₁ ≤ 16), lenW a b w₁ 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w₁ hw => ?_
          split_ifs with h
          · rfl
          · exact hz w₁ hw h
      _ ≤ ∑ _w₁ ∈ W.filter (fun w₁ => 1 ≤ w₁ ∧ w₁ ≤ 16), (b - a) :=
          Finset.sum_le_sum fun w₁ _ => hle w₁
      _ = ((W.filter (fun w₁ => 1 ≤ w₁ ∧ w₁ ≤ 16)).card : ℝ) * (b - a) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 16 * (b - a) := by
          refine mul_le_mul_of_nonneg_right ?_ hba
          have hsub : W.filter (fun w₁ => 1 ≤ w₁ ∧ w₁ ≤ 16) ⊆ Finset.Icc (1 : ℤ) 16 := by
            intro w₁ hw
            exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hw).2
          have := Finset.card_le_card hsub
          rw [Int.card_Icc] at this
          have h16 : ((16 : ℤ) + 1 - 1).toNat = 16 := by norm_num
          rw [h16] at this
          exact_mod_cast this
      _ ≤ 33 * (b - a) := by linarith
  · -- w₂ ≠ 0
    set ℓ := (255 / 16) / |(w₂ : ℝ)| with hℓ
    have hw2 : (0 : ℝ) < |(w₂ : ℝ)| := abs_pos.mpr (by exact_mod_cast h0)
    have hℓ0 : 0 ≤ ℓ := by positivity
    have hleℓ : ∀ w₁, lenW a b w₁ w₂ ≤ ℓ := by
      intro w₁
      unfold lenW hiW loW
      apply max_le hℓ0
      have e1 : min (min b 1) (intW w₁ w₂).2 ≤ (intW w₁ w₂).2 := min_le_right _ _
      have e2 : (intW w₁ w₂).1 ≤ max (max a 0) (intW w₁ w₂).1 := le_max_right _ _
      have e3 := largura_intW (w₁ := w₁) h0
      linarith
    set M₁ := min (a * w₂) (b * w₂) with hM₁
    set M₂ := max (a * w₂) (b * w₂) with hM₂
    have hM : M₂ - M₁ = |(w₂ : ℝ)| * (b - a) := by
      rcases le_or_gt 0 (w₂ : ℝ) with hw | hw
      · have e1 : a * w₂ ≤ b * w₂ := mul_le_mul_of_nonneg_right hab hw
        rw [hM₁, hM₂, min_eq_left e1, max_eq_right e1, abs_of_nonneg hw]; ring
      · have e1 : b * w₂ ≤ a * w₂ := mul_le_mul_of_nonpos_right hab hw.le
        rw [hM₁, hM₂, min_eq_right e1, max_eq_left e1, abs_of_neg hw]; ring
    -- os w₁ com termo positivo estão num intervalo inteiro curto
    have hmem : ∀ w₁ ∈ W, 0 < lenW a b w₁ w₂ →
        w₁ ∈ Finset.Icc ⌈(1 / 16 : ℝ) - M₂⌉ ⌊(16 : ℝ) - M₁⌋ := by
      intro w₁ _ hpos
      have hlt : loW a w₁ w₂ < hiW b w₁ w₂ := by
        unfold lenW at hpos
        by_contra hc; push Not at hc
        rw [max_eq_left (by linarith)] at hpos; exact lt_irrefl _ hpos
      set r := loW a w₁ w₂ with hr
      have hra : a ≤ r := (le_max_left _ _).trans (le_max_left _ _)
      have hr0 : (intW w₁ w₂).1 ≤ r := le_max_right _ _
      have hrb : r ≤ b := hlt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hr1 : r ≤ (intW w₁ w₂).2 := hlt.le.trans (min_le_right _ _)
      obtain ⟨t1, t2⟩ := tau_de_intW h0 hr0 hr1
      have hrw1 : r * w₂ ≤ M₂ := by
        rcases le_or_gt 0 (w₂ : ℝ) with hw | hw
        · exact (mul_le_mul_of_nonneg_right hrb hw).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right hra hw.le).trans (le_max_left _ _)
      have hrw2 : M₁ ≤ r * w₂ := by
        rcases le_or_gt 0 (w₂ : ℝ) with hw | hw
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hra hw)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hrb hw.le)
      refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · linarith
      · linarith
    have hcard : ((W.filter (fun w₁ => 0 < lenW a b w₁ w₂)).card : ℝ)
        ≤ |(w₂ : ℝ)| * (b - a) + 17 := by
      have hsub : W.filter (fun w₁ => 0 < lenW a b w₁ w₂)
          ⊆ Finset.Icc ⌈(1 / 16 : ℝ) - M₂⌉ ⌊(16 : ℝ) - M₁⌋ := by
        intro w₁ hw
        obtain ⟨hw1, hw2'⟩ := Finset.mem_filter.mp hw
        exact hmem w₁ hw1 hw2'
      have h1 : ((W.filter (fun w₁ => 0 < lenW a b w₁ w₂)).card : ℝ)
          ≤ ((Finset.Icc ⌈(1 / 16 : ℝ) - M₂⌉ ⌊(16 : ℝ) - M₁⌋).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := card_Icc_int_le ⌈(1 / 16 : ℝ) - M₂⌉ ⌊(16 : ℝ) - M₁⌋
      have h3 : (⌊(16 : ℝ) - M₁⌋ : ℝ) ≤ 16 - M₁ := Int.floor_le _
      have h4 : (1 / 16 : ℝ) - M₂ ≤ (⌈(1 / 16 : ℝ) - M₂⌉ : ℝ) := Int.le_ceil _
      have h5 : max ((⌊(16 : ℝ) - M₁⌋ : ℝ) + 1 - ⌈(1 / 16 : ℝ) - M₂⌉) 0
          ≤ |(w₂ : ℝ)| * (b - a) + 17 := by
        apply max_le
        · linarith
        · have : 0 ≤ |(w₂ : ℝ)| * (b - a) := mul_nonneg hw2.le hba
          linarith
      linarith
    calc ∑ w₁ ∈ W, lenW a b w₁ w₂
        = ∑ w₁ ∈ W.filter (fun w₁ => 0 < lenW a b w₁ w₂), lenW a b w₁ w₂ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          split_ifs with h
          · rfl
          · exact le_antisymm (not_lt.mp h) (lenW_nonneg _ _ _ _)
      _ ≤ ∑ _w₁ ∈ W.filter (fun w₁ => 0 < lenW a b w₁ w₂), min (b - a) ℓ :=
          Finset.sum_le_sum fun w₁ _ => le_min (hle w₁) (hleℓ w₁)
      _ = ((W.filter (fun w₁ => 0 < lenW a b w₁ w₂)).card : ℝ) * min (b - a) ℓ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (|(w₂ : ℝ)| * (b - a) + 17) * min (b - a) ℓ :=
          mul_le_mul_of_nonneg_right hcard (le_min hba hℓ0)
      _ ≤ |(w₂ : ℝ)| * (b - a) * ℓ + 17 * (b - a) := by
          have e1 : min (b - a) ℓ ≤ ℓ := min_le_right _ _
          have e2 : min (b - a) ℓ ≤ b - a := min_le_left _ _
          have e3 : 0 ≤ |(w₂ : ℝ)| * (b - a) := mul_nonneg hw2.le hba
          nlinarith
      _ = (255 / 16) * (b - a) + 17 * (b - a) := by
          rw [hℓ]; field_simp
      _ ≤ 33 * (b - a) := by nlinarith

end H1Lichtman

#print axioms H1Lichtman.x0V_inv
#print axioms H1Lichtman.cor101_le
#print axioms H1Lichtman.intW_de_tau
#print axioms H1Lichtman.soma_sobreposicao
