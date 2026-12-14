/-
# Linha e coluna cruas para um núcleo qualquer em t   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". As cotas cruas de H13Cruas (Lichtman (11.8)) para a transição
  com H^min trocado por um núcleo K(t; a, b) suportado em |t| < 9Y: servem para H^maj e para o indicador
  cru [fase = 0] nas arestas ligadas.

DEFINIÇÕES
  transK K D σ c σ' = [condT]·pesoR·K(det/d; a, b).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `abs_pesoR_le` : |pesoR| ≤ (nA+1)^{−k}·∏_i fcB(P, a_i)/V_i, se D ≤ d.
  * `lin_de_pesoR` : pesoR ≠ 0 ⟹ as retas guardadas dos primos promovidos são as do alvo.
  * `coluna_pesoR` : |pesoR|·m(s)/m(s') ≤ (nA+1)^{−k}·∏_{I}V_i^{−1}·∏_i(guardado ou ν(b_i)).
  * `soma_alvos_K`, `soma_fontes_K` : Σ_{alvos (fontes)} [d | det]·F(det/d) ≤ 16·Σ_{|k| ≤ ⌈9Y⌉} F(±k)
    para F ≥ 0 suportada em |k| < 9Y.
  * `linha_transK` : Σ_{s', c} ‖transK‖ ≤ 2^k·16·H_K·∏_i(1 + B/V_i), se Σ_k ‖K(k; a, b)‖ ≤ H_K.
  * `coluna_transK` : Σ_{s, c} ‖transK‖·m(s)/m(s') ≤ 2^k·16·H_K·(1+B)^k·∏_i(1 + 1/V_i),
    se Σ_k ‖K(−k; a, b)‖ ≤ H_K.

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0, DYM > 0; o suporte e a soma de K.

DE ONDE VÊM AS HIPÓTESES
  * para K = H^maj: `norm_Hmaj_le` (H1Nucleos); para K = [fase = 0]: um único t por (a, b).
-/
import H13SomasAbst
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Cotas pontuais do peso `pesoR` -/

theorem abs_pesoR_le {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) (hD1 : Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ)) :
    |O.pesoR Dd σ c σ'| ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i := by
  unfold pesoR
  have hd0 : (0 : ℝ) < prodTup (dPos σ.2.1 c.1) := lt_of_lt_of_le hD hD1
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  have hp0 : 0 ≤ O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) := by
    unfold pesoT
    have := H.hη0 (aProd (bPos σ'.2.1 c.1) / O.Y)
    have := H.hη0 (aProd (bPos σ.2.1 c.1) / O.Y)
    positivity
  have hp1 : O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) ≤ 1 / O.V := by
    unfold pesoT
    have e1 := H.hη1 (aProd (bPos σ'.2.1 c.1) / O.Y)
    have e2 := H.hη1 (aProd (bPos σ.2.1 c.1) / O.Y)
    have e3 := H.hη0 (aProd (bPos σ'.2.1 c.1) / O.Y)
    have e4 := H.hη0 (aProd (bPos σ.2.1 c.1) / O.Y)
    have hq : Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V ≤ 1 / O.V := by
      apply div_le_div_of_nonneg_right _ hVpos.le
      rw [div_le_one hd0]; exact hD1
    have hq0 : 0 ≤ Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V := by positivity
    calc Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V * O.η (aProd (bPos σ'.2.1 c.1) / O.Y) *
          O.η (aProd (bPos σ.2.1 c.1) / O.Y)
        ≤ Dd / (prodTup (dPos σ.2.1 c.1) : ℝ) / O.V * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hq0) e2 e4 (by positivity)
      _ ≤ 1 / O.V := by linarith
  have hprod : |∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1|
      ≤ ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => abs_fatorChega_le _ _ _)
  have hk : (0 : ℝ) < 1 / ((O.nA + 1 : ℝ) ^ O.J.card) := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hp0]
  have hf0 : 0 ≤ ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) :=
    Finset.prod_nonneg (fun i _ => fcB_nonneg _ _)
  have e5 : (1 / O.V) * ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i))
      = ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i := by
    rw [um_div_V hV, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    ring
  calc 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) *
        |∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1|
      ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (1 / O.V) *
          ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp1 hk.le) hprod (abs_nonneg _)
        have := hVpos; positivity
    _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
          ∏ i : O.J, fcB σ.2.2 (σ'.2.1 i (c.1 i)) / O.Vi i := by
        rw [mul_assoc, e5]

/-- Peso não nulo ⟹ as retas guardadas dos primos promovidos são as do alvo. -/
theorem lin_de_pesoR {Dd : ℝ} (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM)
    (h : O.pesoR Dd σ c σ' ≠ 0) :
    ∀ i : O.J, ∀ ℓ, (σ'.2.1 i (c.1 i), ℓ) ∈ σ.2.2 → ℓ = linP (σ'.2.1 i (c.1 i)) σ'.1 := by
  classical
  intro i ℓ hℓ
  have hf : ∏ i : O.J, fatorChega bwMedio σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1 ≠ 0 := by
    intro h0; apply h; unfold pesoR; rw [h0, mul_zero]
  have hfi := (Finset.prod_ne_zero_iff.mp hf) i (Finset.mem_univ _)
  unfold fatorChega at hfi
  rw [if_pos ⟨ℓ, hℓ⟩] at hfi
  by_contra hne
  apply hfi
  rw [if_neg]
  push Not
  exact ⟨ℓ, hℓ, hne⟩

open Classical in
/-- **A cota pontual da coluna para o peso** (sem o núcleo em `t`). -/
theorem coluna_pesoR {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (s s' : O.SM Dd B)
    (c : O.Escolha) (hcT : O.condT Dd s.1 c s'.1) :
    |O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1 ≤
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
        1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i)))) := by
  have hRHS0 : 0 ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
        1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i)))) := by
    apply mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
      have := hV i i.2; positivity)))
    exact Finset.prod_nonneg (fun i _ => by split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
  by_cases hne : O.pesoR Dd s.1 c s'.1 = 0
  · rw [hne, abs_zero, zero_mul, zero_div]; exact hRHS0
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  obtain ⟨hc, hD1, _, _, hm, _, _⟩ := hcT
  have hl := lin_de_pesoR s.1 c s'.1 hne
  have hb1' := abs_pesoR_le H hV hD s.1 c s'.1 hD1
  have hb1 : |O.pesoR Dd s.1 c s'.1| ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
      (∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i) * 1 := by rw [mul_one]; exact hb1'
  have hraz : O.medM s.1 * (∏ i : O.J, O.nuP (s'.1.2.1 i (c.1 i))) *
        ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i))
      = O.medM s'.1 * (∏ i : O.J, O.nuP (s.1.2.1 i (c.1 i))) *
        ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
          O.nuP (s'.1.2.1 i (c.1 i)) := razao_medida HS s s' c hc hm hl
  -- os primos que chegam
  have hfc : ∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i
      = (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
          1 / O.Vi i) *
        ((∏ i : O.J, O.nuP (s'.1.2.1 i (c.1 i))) /
          ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
            O.nuP (s'.1.2.1 i (c.1 i))) := by
    have e1 : ∀ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i =
        if (∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 1 / O.Vi i
        else O.nuP (s'.1.2.1 i (c.1 i)) := by
      intro i
      unfold fcB
      by_cases hi : ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, nuP_eq hdisj i.2 (tup_mem s' i (c.1 i)), div_div, mul_comm]
    rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_ite]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2)
      (fun i : O.J => O.nuP (s'.1.2.1 i (c.1 i)))]
    have hIpos : 0 < ∏ i ∈ Finset.univ.filter
        (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2), O.nuP (s'.1.2.1 i (c.1 i)) :=
      Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s' i (c.1 i)))
    rw [mul_div_cancel_left₀ _ hIpos.ne']
  -- os primos que saem
  have hbfac : ∏ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i)))
      = (∏ i : O.J, O.nuP (s.1.2.1 i (c.1 i))) / ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) := by
    have e2 : ∀ i : O.J, (if i ∈ c.2 then
        (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
        else O.nuP (s.1.2.1 i (c.1 i))) = if i ∈ c.2 then 1 else O.nuP (s.1.2.1 i (c.1 i)) := by
      intro i
      by_cases h1 : i ∈ c.2
      · have h2 : ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 := by
          refine ⟨linP (s.1.2.1 i (c.1 i)) s.1.1, ?_⟩
          rw [hm]
          unfold memNova
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, h1, rfl⟩)
        rw [if_pos h1, if_pos h2, if_pos h1]
      · rw [if_neg h1, if_neg h1]
    rw [Finset.prod_congr rfl (fun i _ => e2 i), Finset.prod_ite, Finset.prod_const_one, one_mul]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : O.J => i ∈ c.2)
      (fun i : O.J => O.nuP (s.1.2.1 i (c.1 i)))]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hYpos : 0 < ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) :=
      Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s i (c.1 i)))
    rw [mul_div_cancel_left₀ _ hYpos.ne']
  have hWpos : 0 < ∏ i ∈ Finset.univ.filter
      (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2), O.nuP (s'.1.2.1 i (c.1 i)) :=
    Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s' i (c.1 i)))
  have hYpos : 0 < ∏ i ∈ c.2, O.nuP (s.1.2.1 i (c.1 i)) :=
    Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s i (c.1 i)))
  have hres := alg_coluna hb1 hfc hbfac hraz (medM_pos HS hV s') (medM_pos HS hV s).le hWpos hYpos
  rw [mul_one] at hres
  exact hres


/-! ## 2. A transição com um núcleo qualquer em `t` -/

open Classical in
/-- `transM` com `H^min` trocado por um núcleo `K(t; a, b)`. -/
noncomputable def transK (K : ℤ → ℤ → ℤ → ℂ) (Dd : ℝ) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) : ℂ :=
  if O.condT Dd σ c σ' then (O.pesoR Dd σ c σ' : ℂ) *
    K (detN σ.1 σ'.1 / (prodTup (dPos σ.2.1 c.1) : ℤ)) (aProd (bPos σ'.2.1 c.1))
      (aProd (bPos σ.2.1 c.1))
  else 0

end DadosOp

theorem soma_alvos_K {Y : ℝ} {v : ℕ × ℕ} (hcop : Nat.Coprime v.1 v.2)
    {X : ℕ} (hX : 1 ≤ X) (hx : X ≤ v.1) (S : Finset (ℕ × ℕ)) (lo : ℕ)
    (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X) (d : ℕ) (hd : 0 < d)
    (F : ℤ → ℝ) (hF0 : ∀ k, 0 ≤ F k) (hFs : ∀ k, F k ≠ 0 → |(k : ℝ)| < 9 * Y) :
    ∑ w ∈ S, (if (d : ℤ) ∣ detN v w then F (detN v w / d) else 0) ≤
      16 * ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, F k := by
  apply soma_alvos_gen hcop hX hx S lo hS d hd _ F hF0
  intro k hk
  have habs := hFs k hk
  rw [Finset.mem_Icc]
  rw [abs_lt] at habs
  constructor
  · have : -(⌈9 * Y⌉ : ℝ) ≤ (k : ℝ) := by have := Int.le_ceil (9 * Y); linarith
    exact_mod_cast this
  · have : (k : ℝ) ≤ (⌈9 * Y⌉ : ℝ) := by have := Int.le_ceil (9 * Y); linarith
    exact_mod_cast this

theorem soma_fontes_K {Y : ℝ} {v' : ℕ × ℕ} (hcop : Nat.Coprime v'.1 v'.2)
    {X : ℕ} (hX : 1 ≤ X) (hx : X ≤ v'.1) (S : Finset (ℕ × ℕ)) (lo : ℕ)
    (hS : ∀ w ∈ S, lo ≤ w.1 ∧ w.1 ≤ lo + 15 * X) (d : ℕ) (hd : 0 < d)
    (F : ℤ → ℝ) (hF0 : ∀ k, 0 ≤ F k) (hFs : ∀ k, F k ≠ 0 → |(k : ℝ)| < 9 * Y) :
    ∑ w ∈ S, (if (d : ℤ) ∣ detN w v' then F (detN w v' / d) else 0) ≤
      16 * ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, F (-k) := by
  have e : ∀ w ∈ S, (if (d : ℤ) ∣ detN w v' then F (detN w v' / d) else 0)
      = (if (d : ℤ) ∣ detN v' w then F (-(detN v' w / d)) else 0) := by
    intro w _
    rw [detN_anti v' w]
    by_cases h : (d : ℤ) ∣ detN v' w
    · rw [if_pos (dvd_neg.mpr h), if_pos h, Int.neg_ediv_of_dvd h]
    · rw [if_neg (fun h' => h (dvd_neg.mp h')), if_neg h]
  rw [Finset.sum_congr rfl e]
  apply soma_alvos_K (Y := Y) hcop hX hx S lo hS d hd (fun k => F (-k)) (fun k => hF0 _)
  intro k hk
  have := hFs (-k) hk
  rw [Int.cast_neg, abs_neg] at this
  exact this

namespace DadosOp

variable {O : DadosOp}

open Classical in
/-- **A linha crua de `transK`** (Lichtman (11.8)). -/
theorem linha_transK {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (K : ℤ → ℤ → ℤ → ℂ) (hKs : ∀ t a b, K t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y) {Hk : ℝ}
    (hKsum : ∀ a b, ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖K k a b‖ ≤ Hk)
    (s : O.SM Dd B) :
    ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transK K Dd s.1 c s'.1‖ ≤
      2 ^ O.J.card * (16 * Hk) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) := by
  have hHk : 0 ≤ Hk := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hKsum 0 0)
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have hvcop := (mem_SM s).2.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s.1.1.1 := by
    have := SM_caixa s
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hPB : s.1.2.2.card ≤ B := by
    have := (mem_SM s).2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  have hpres := soma_a_prescrita HS hV s.1.2.2 hPB (∅ : Finset O.J) (fun _ => 0) zero_le_one
    (nuP_le_one HS hV)
  simp only [Finset.notMem_empty, ↓reduceIte, mul_one, Finset.prod_empty, Finset.card_empty,
    pow_zero, one_mul] at hpres
  have hprod0 : ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) ≥ 0 :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hcada : ∀ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transK K Dd s.1 c s'.1‖ ≤
      1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) := by
    intro c
    have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
    refine (soma_alvos_abst s c (fun s' => ‖O.transK K Dd s.1 c s'.1‖) (fun _ => norm_nonneg _) ?_
      (fun y => 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, fcB s.1.2.2 (y.2 i) / O.Vi i) *
        (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 y.1 then
          ‖K (detN s.1.1 y.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd y.2)
            (aProd (bPos s.1.2.1 c.1))‖ else 0)) ?_ ?_).trans ?_
    · intro s' h
      have hne : O.transK K Dd s.1 c s'.1 ≠ 0 := fun h0 => h (by rw [h0, norm_zero])
      unfold transK at hne
      split_ifs at hne with hcT
      · exact ⟨hcT.1, hcT.2.2.2.2.1⟩
      · exact absurd rfl hne
    · intro y
      apply mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
      split_ifs <;> simp
    · intro s'
      unfold transK
      split_ifs with hcT h2
      · obtain ⟨_, hD1, _, _, _, _, _⟩ := hcT
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_pesoR_le H hV hD s.1 c s'.1 hD1) (norm_nonneg _)
      · exact absurd hcT.2.2.2.1 h2
      · rw [norm_zero]
        apply mul_nonneg (mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
        first | exact norm_nonneg _ | exact le_refl 0 | simp
      · rw [norm_zero]
        apply mul_nonneg (mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
        first | exact norm_nonneg _ | exact le_refl 0 | simp
    · rw [Finset.sum_product, Finset.sum_comm]
      have hcx := caixaV_limites hDYM
      calc ∑ a ∈ Afam O.α O.x O.J, ∑ v' ∈ O.caixaV Dd,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i) *
            (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 v' then
              ‖K (detN s.1.1 v' / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd a)
                (aProd (bPos s.1.2.1 c.1))‖ else 0)
          = ∑ a ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i) *
            ∑ v' ∈ O.caixaV Dd,
            (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 v' then
              ‖K (detN s.1.1 v' / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd a)
                (aProd (bPos s.1.2.1 c.1))‖ else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            exact (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i) *
            (16 * Hk) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity)
              (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
            refine (soma_alvos_K (Y := O.Y) hvcop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊ hcx
              (prodTup (dPos s.1.2.1 c.1)) hd0
              (fun k => ‖K k (aProd a) (aProd (bPos s.1.2.1 c.1))‖) (fun _ => norm_nonneg _)
              (fun k hk => hKs k _ _ (fun h0 => hk (by rw [h0, norm_zero])))).trans ?_
            exact mul_le_mul_of_nonneg_left (hKsum _ _) (by norm_num)
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
            ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left hpres (by positivity)
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transK K Dd s.1 c s'.1‖
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
          ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) := Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (16 * Hk) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp


open Classical in
/-- **A coluna crua de `transK`** (Lichtman (11.8), adjunta). -/
theorem coluna_transK {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (K : ℤ → ℤ → ℤ → ℂ) (hKs : ∀ t a b, K t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y) {Hk : ℝ}
    (hKsum : ∀ a b, ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖K (-k) a b‖ ≤ Hk)
    (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.transK K Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 ≤
      2 ^ O.J.card * (16 * Hk) * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) := by
  have hHk : 0 ≤ Hk := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hKsum 0 0)
  set Cb : ℝ := (1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i) with hCb
  have hm' := medM_pos HS hV s'
  have hv'cop : Nat.Coprime s'.1.1.1 s'.1.1.2 := (mem_SM s').2.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s'.1.1.1 := by
    have := SM_caixa s'
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hPB : s'.1.2.2.card ≤ B := by
    have := (mem_SM s').2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transK K Dd s.1 c s'.1‖ * O.medM s.1 /
      O.medM s'.1 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) := by
    intro c
    set v' := s'.1.1 with hv'
    set P' := s'.1.2.2 with hP'
    set a := bPos s'.1.2.1 c.1 with ha
    set d := prodTup (dPos s'.1.2.1 c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s').1 c.1)
    set Φ : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J → ℝ := fun y =>
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (y.2.1 i, ℓ) ∈ P' then (1 : ℝ) else 0)
        else O.nuP (y.2.1 i))) *
      (if (d : ℤ) ∣ detN y.1 v' then
        ‖K (detN y.1 v' / (d : ℤ)) (aProd a) (aProd y.2.1)‖ else 0) with hΦ
    have hΦ0 : ∀ y, 0 ≤ Φ y := by
      intro y
      rw [hΦ]; dsimp only
      apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) _) _)
      · split_ifs <;> simp
      · exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
      · exact Finset.prod_nonneg (fun i _ => by
          split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
    refine (soma_fontes_abst s' c
      (fun s => ‖O.transK K Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1) ?_ ?_ Φ hΦ0 ?_).trans ?_
    · intro s; have := medM_pos HS hV s; positivity
    · intro s h
      have hne : O.transK K Dd s.1 c s'.1 ≠ 0 := fun h0 => h (by rw [h0, norm_zero, zero_mul, zero_div])
      unfold transK at hne
      split_ifs at hne with hcT
      · have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by intro h0; apply hne; rw [h0]; simp
        exact ⟨hcT.1, hcT.2.2.2.2.1, lin_de_pesoR s.1 c s'.1 hpR⟩
      · exact absurd rfl hne
    · intro s
      unfold transK
      split_ifs with hcT
      · have hdt : dPos s'.1.2.1 c.1 = dPos s.1.2.1 c.1 := hcT.1.1
        have hdv : (d : ℤ) ∣ detN s.1.1 v' := by
          have := hcT.2.2.2.1
          rw [hd, hdt]; exact this
        have hcp := coluna_pesoR H HS hV hD s s' c hcT
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have e : |O.pesoR Dd s.1 c s'.1| * ‖K (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ * O.medM s.1 / O.medM s'.1 =
            (|O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1) *
            ‖K (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
              (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ := by ring
        rw [e]
        simp only [hΦ]
        rw [if_pos hdv, show (prodTup (dPos s.1.2.1 c.1) : ℤ) = (d : ℤ) by rw [hd, hdt]]
        exact mul_le_mul_of_nonneg_right hcp (norm_nonneg _)
      · rw [norm_zero, zero_mul, zero_div]; exact hΦ0 _
    · have hfonte : ∀ bb : O.J → ℕ, ∑ v ∈ O.caixaV Dd,
          (if (d : ℤ) ∣ detN v v' then
            ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) ≤ 16 * Hk := by
        intro bb
        refine (soma_fontes_K (Y := O.Y) hv'cop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊
          (caixaV_limites hDYM) d hd0 (fun k => ‖K k (aProd a) (aProd bb)‖)
          (fun _ => norm_nonneg _) (fun k hk => hKs k _ _ (fun h0 => hk (by rw [h0, norm_zero])))).trans ?_
        exact mul_le_mul_of_nonneg_left (hKsum _ _) (by norm_num)
      have hsomab : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
            (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))
          ≤ (1 + (B : ℝ)) ^ O.J.card := by
        have e : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
            (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))
            = ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
              (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p) := by
          unfold Afam
          rw [Finset.prod_univ_sum]
        rw [e]
        calc ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
              (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p)
            ≤ ∏ _i : O.J, (1 + (B : ℝ)) := by
              apply Finset.prod_le_prod₀
              · intro i _
                apply Finset.sum_nonneg
                intro p _
                split_ifs <;> first | exact nuP_nonneg hV _ | norm_num
              · intro i _
                by_cases hi : i ∈ c.2
                · simp only [hi, ↓reduceIte]
                  rw [Finset.sum_boole]
                  have := card_pendentes_le P' (Pint O.α O.x i)
                  have h2 : (((Pint O.α O.x i).filter (fun p => ∃ ℓ, (p, ℓ) ∈ P')).card : ℝ) ≤ B := by
                    exact_mod_cast this.trans hPB
                  linarith
                · simp only [hi, ↓reduceIte]
                  have h1 : ∑ p ∈ Pint O.α O.x i, O.nuP p ≤ ∑ p ∈ Pint O.α O.x i, O.wP i p :=
                    Finset.sum_le_sum (fun p hp => nuP_le_wP HS hV i.2 hp)
                  rw [soma_wP (hV i i.2)] at h1
                  have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
                  linarith
          _ = (1 + (B : ℝ)) ^ O.J.card := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hsomaI : ∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i = ∏ i : O.J, (1 + 1 / O.Vi i) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
      calc ∑ y ∈ O.caixaV Dd ×ˢ (Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (Finset O.J))), Φ y
          = ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J, ∑ v ∈ O.caixaV Dd, Φ (v, bb, I) := by
            rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product, Finset.sum_comm]
        _ ≤ ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J,
              1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                else O.nuP (bb i))) * (16 * Hk) := by
            refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun bb _ => ?_))
            have hA0 : (0 : ℝ) ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                  else O.nuP (bb i))) := by
              apply mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
                have := hV i i.2; positivity)))
              exact Finset.prod_nonneg (fun i _ => by
                split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
            have e := Finset.mul_sum (O.caixaV Dd) (fun v => if (d : ℤ) ∣ detN v v' then
                ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0)
              (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                  else O.nuP (bb i))))
            calc ∑ v ∈ O.caixaV Dd, Φ (v, bb, I)
                = ∑ v ∈ O.caixaV Dd, (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                    (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                      else O.nuP (bb i)))) * (if (d : ℤ) ∣ detN v v' then
                    ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) := rfl
              _ = _ := e.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (hfonte bb) hA0
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
              ((∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i) *
                ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
                  (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun bb _ => ?_)
            ring
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
              ((∏ i : O.J, (1 + 1 / O.Vi i)) * (1 + (B : ℝ)) ^ O.J.card) := by
            rw [hsomaI]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left hsomab
            exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) := by rw [hCb]; ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transK K Dd s.1 c s'.1‖ * O.medM s.1 /
        O.medM s'.1
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (16 * Hk) * Cb := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.coluna_pesoR
#print axioms H1Lichtman.DadosOp.linha_transK
#print axioms H1Lichtman.DadosOp.coluna_transK
