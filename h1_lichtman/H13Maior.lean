/-
# A parte dos arcos maiores das arestas ligadas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.14): ‖E^{link,maj}‖ é pequena por Schur — quando
  um primo volta da memória, a reta guardada restringe o alvo (contagem Y/p + Y^{0,8} em vez de Y); quando
  só se guardam primos, a aresta invertida restringe a fonte do mesmo modo.

DEFINIÇÕES
  CntR Y Pmin = (48·16²Y + 8·16Y^{1/2} + 6·16Y^{0,8} + 1)/Pmin + (6·16Y^{0,8} + 1) + (4·16Y^{1/2} + 1).
  kMaiorI = kMaior nas transições com algum primo que volta;  kMaiorS = kMaior nas outras (só guardam).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `abs_lt_de_Hmaj` : H^maj(t; a, b) ≠ 0 ⟹ |t| < 9Y.
  * `kMaior_IS`, `norm_kMaiorI_le`, `norm_kMaiorS_le` : kMaior = kMaiorI + kMaiorS, e ambas ≤ ‖transK H^maj‖.
  * `linha_maiorI` : Σ_{s', c} ‖kMaiorI‖ ≤ 2^k·∏_i(1 + B/V_i)·(16L^{3A₀}/Y)·(k·CntR(Y, Pmin)).
  * `coluna_maiorS` : Σ_{s, c} ‖kMaiorS‖·m(s)/m(s') ≤ 2^k·(1+B)^k·∏_i(1 + 1/V_i)·(16L^{3A₀}/Y)·(k·CntR(Y, Pmin)).
  * `norma_maior` : ‖E^{link,maj}‖²_{L²(m)} ≤ 2·(R_I·C_cru + R_cru·C_S), com R_I, C_S os dois acima e
    R_cru, C_cru as cotas cruas de `transK` com H^maj (H_K = #[−⌈9Y⌉,⌈9Y⌉]·16L^{3A₀}/Y).

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0, DYM > 0, Y ≥ 1, e Pmin > 0 abaixo de todos os primos dos intervalos.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1), (6.1); Pmin: os intervalos 𝒫_i começam em e^{λ_i} ≥ e^{L^α}.
-/
import H13TransK
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

theorem abs_lt_de_Hmaj {L A₀ Y : ℝ} (hY : 0 < Y) {t a b : ℤ} (h : Hmaj L A₀ Y t a b ≠ 0) :
    |(t : ℝ)| < 9 * Y := by
  by_contra hc
  push Not at hc
  apply h
  unfold Hmaj
  have : 9 ≤ |(t : ℝ) / Y| := by
    rw [abs_div, abs_of_pos hY, le_div_iff₀ hY]; linarith
  rw [psi1_eq_zero this]; simp

/-- A constante de contagem numa reta com `c = 16`. -/
noncomputable def CntR (Y Pmin : ℝ) : ℝ :=
  (48 * 16 ^ 2 * Y + 8 * 16 * Y ^ (1 / 2 : ℝ) + 6 * 16 * Y ^ (0.8 : ℝ) + 1) / Pmin +
    (6 * 16 * Y ^ (0.8 : ℝ) + 1) + (4 * 16 * Y ^ (1 / 2 : ℝ) + 1)

theorem CntR_nonneg {Y Pmin : ℝ} (hY : 0 ≤ Y) (hP : 0 < Pmin) : 0 ≤ CntR Y Pmin := by
  unfold CntR
  have h1 := Real.rpow_nonneg hY (1 / 2 : ℝ)
  have h2 := Real.rpow_nonneg hY (0.8 : ℝ)
  positivity

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. As duas partes da aresta maior -/

open Classical in
/-- A parte maior com promoção (`I ≠ ∅`). -/
noncomputable def kMaiorI (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then O.kMaior Dd s c s' else 0

open Classical in
/-- A parte maior sem promoção (`I = ∅`, logo `S ≠ ∅`). -/
noncomputable def kMaiorS (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then 0 else O.kMaior Dd s c s'

theorem kMaior_IS {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kMaior Dd s c s' = O.kMaiorI Dd s c s' + O.kMaiorS Dd s c s' := by
  unfold kMaiorI kMaiorS
  split_ifs <;> ring

open Classical in
theorem kMaior_eq_transK {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kMaior Dd s c s' = if (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 0
      else O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 := rfl

theorem norm_kMaiorI_le {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kMaiorI Dd s c s'‖ ≤ ‖O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kMaiorI
  rw [kMaior_eq_transK]
  split_ifs <;> simp

theorem norm_kMaiorS_le {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kMaiorS Dd s c s'‖ ≤ ‖O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kMaiorS
  rw [kMaior_eq_transK]
  split_ifs <;> simp

/-! ## 2. A linha da parte com promoção: o ganho da reta -/

open Classical in
/-- **A linha da aresta maior com promoção** (Lichtman (11.14)): a reta guardada do primo que volta
restringe o alvo a uma congruência; a contagem `CntR` substitui a contagem crua `≍ Y`. -/
theorem linha_maiorI {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {Pmin : ℝ} (hP0 : 0 < Pmin)
    (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ)) (s : O.SM Dd B) :
    ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kMaiorI Dd s c s'‖ ≤
      2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
  have hY := H.hY
  have hL3 : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := by
    have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hCnt := CntR_nonneg hY.le hP0
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have hprod0 : 0 ≤ ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hRHS0 : 0 ≤ 2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
      ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) :=
    mul_nonneg (mul_nonneg (by positivity) hprod0) (mul_nonneg hL3 (mul_nonneg (by positivity) hCnt))
  by_cases hgood : O.bomL (s.1.1, s.1.2.1)
  swap
  · have h0 : ∀ s' c, O.kMaiorI Dd s c s' = 0 := by
      intro s' c
      have := norm_kMaiorI_le s c s'
      have h2 : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 = 0 := by
        unfold transK; rw [if_neg (fun h => hgood h.2.2.2.2.2.1)]
      rw [h2, norm_zero] at this
      exact norm_le_zero_iff.mp this
    simp only [h0, norm_zero, Finset.sum_const_zero]
    exact hRHS0
  have hvcop := (mem_SM s).2.2
  have hcons := consist_SM s
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s.1.1.1 := by
    have := SM_caixa s
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hx0 : 1 ≤ s.1.1.1 := le_trans hX1 hXv
  have hPB : s.1.2.2.card ≤ B := by
    have := (mem_SM s).2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  have hpres := soma_a_prescrita HS hV s.1.2.2 hPB (∅ : Finset O.J) (fun _ => 0) zero_le_one
    (nuP_le_one HS hV)
  simp only [Finset.notMem_empty, ↓reduceIte, mul_one, Finset.prod_empty, Finset.card_empty,
    pow_zero, one_mul] at hpres
  have hcx := caixaV_limites hDYM
  -- p ∤ d para um primo fora da tupla
  have hnd : ∀ (c : O.Escolha) (p : ℕ), p.Prime → (∀ i j, p ≠ s.1.2.1 i j) →
      ¬ (p : ℤ) ∣ ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) := by
    intro c p hp hpt hdv
    have hdv' : p ∣ prodTup (dPos s.1.2.1 c.1) := Int.natCast_dvd_natCast.mp hdv
    unfold prodTup at hdv'
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdv'
    obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hi
    have hq : (dPos s.1.2.1 c.1 i j).Prime := by
      have := (mem_Tup.mp (dPos_mem_Tup (mem_SM s).1 c.1) i).1 j
      exact prime_of_mem_Pint this
    have heq : p = dPos s.1.2.1 c.1 i j := (Nat.prime_dvd_prime_iff_eq hp hq).mp hj
    apply hpt i ((c.1 i).succAbove j)
    rw [heq]
    have := ins_apply_succAbove c.1 (bPos s.1.2.1 c.1) (dPos s.1.2.1 c.1) i j
    rw [ins_bPos_dPos] at this
    exact this.symm
  -- a contagem numa reta
  have hconta : ∀ (c : O.Escolha) (p ℓ : ℕ), p.Prime → Pmin ≤ (p : ℝ) →
      ¬ (p : ℤ) ∣ ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) →
      (((O.caixaV Dd).filter (fun v' => ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s.1.1 v' ∧
        |(detN s.1.1 v' : ℝ)| ≤ 9 * (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y ∧
        Nat.Coprime v'.1 v'.2 ∧ linP p v' = ℓ)).card : ℝ) ≤ CntR O.Y Pmin := by
    intro c p ℓ hp hpP hpd
    have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
    set T := (O.caixaV Dd).filter (fun v' => ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ∣
      detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y ∧
      Nat.Coprime v'.1 v'.2) with hT
    have hsub : (O.caixaV Dd).filter (fun v' => ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ∣
        detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y ∧
        Nat.Coprime v'.1 v'.2 ∧ linP p v' = ℓ) ⊆
        T.filter (fun v' => (p : ℤ) ∣ coefA p ℓ * v'.1 + coefB p ℓ * v'.2) := by
      intro v' hv'
      obtain ⟨hvc, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hv'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvc, h1, h2, h3⟩,
        linP_cong hp (nao_dvd_ambos hp h3) h4⟩
    have hTp : ∀ v' ∈ T, ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s.1.1 v' ∧
        |(detN s.1.1 v' : ℝ)| ≤ 16 * (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y ∧
        (v'.1 : ℝ) ≤ 16 * s.1.1.1 := by
      intro v' hv'
      obtain ⟨hvc, h1, h2, _⟩ := Finset.mem_filter.mp hv'
      refine ⟨h1, ?_, ?_⟩
      · have : (0 : ℝ) ≤ (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y := by positivity
        linarith
      · have h5 := (hcx v' hvc).2
        have h6 : v'.1 ≤ 16 * s.1.1.1 := by omega
        exact_mod_cast h6
    have hcr := conta_reta hY1 hd0 hx0 hvcop (hgood.1 c.1) (le_refl 16) T hTp hp hpd
      (coef_nao_dvd hp ℓ)
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hnum : (0 : ℝ) ≤ 48 * 16 ^ 2 * O.Y + 8 * 16 * O.Y ^ (1 / 2 : ℝ) +
        6 * 16 * O.Y ^ (0.8 : ℝ) + 1 := by
      have h1 := Real.rpow_nonneg hY.le (1 / 2 : ℝ)
      have h2 := Real.rpow_nonneg hY.le (0.8 : ℝ)
      positivity
    calc (((O.caixaV Dd).filter (fun v' => ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s.1.1 v' ∧
          |(detN s.1.1 v' : ℝ)| ≤ 9 * (prodTup (dPos s.1.2.1 c.1) : ℕ) * O.Y ∧
          Nat.Coprime v'.1 v'.2 ∧ linP p v' = ℓ)).card : ℝ)
        ≤ ((T.filter (fun v' => (p : ℤ) ∣ coefA p ℓ * v'.1 + coefB p ℓ * v'.2)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := hcr
      _ ≤ CntR O.Y Pmin := by
          unfold CntR
          have := div_le_div_of_nonneg_left hnum hP0 hpP
          linarith
  -- cada escolha
  have hcada : ∀ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kMaiorI Dd s c s'‖ ≤
      1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
    intro c
    set d := prodTup (dPos s.1.2.1 c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
    set G : (ℕ × ℕ) × (O.J → ℕ) → ℝ := fun y =>
      1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, fcB s.1.2.2 (y.2 i) / O.Vi i) *
        (16 * O.L ^ (3 * O.A₀) / O.Y) *
        ∑ i : O.J, ∑ q ∈ s.1.2.2, (if q.1 = y.2 i ∧ (d : ℤ) ∣ detN s.1.1 y.1 ∧
          |(detN s.1.1 y.1 : ℝ)| ≤ 9 * d * O.Y ∧ Nat.Coprime y.1.1 y.1.2 ∧
          linP (y.2 i) y.1 = q.2 then (1 : ℝ) else 0) with hG
    have hG0 : ∀ y, 0 ≤ G y := by
      intro y
      simp only [hG]
      apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le))) hL3)
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun q _ => by split_ifs <;> norm_num))
    refine (soma_alvos_abst s c (fun s' => ‖O.kMaiorI Dd s c s'‖) (fun _ => norm_nonneg _) ?_ G
      hG0 ?_).trans ?_
    · intro s' h
      have hne : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        have := norm_kMaiorI_le s c s'
        rw [h0, norm_zero] at this
        exact le_antisymm this (norm_nonneg _)
      unfold transK at hne
      split_ifs at hne with hcT
      · exact ⟨hcT.1, hcT.2.2.2.2.1⟩
      · exact absurd rfl hne
    · intro s'
      by_cases hz : O.kMaiorI Dd s c s' = 0
      · rw [hz, norm_zero]; exact hG0 _
      have hpend : ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 := by
        by_contra hn; apply hz; unfold kMaiorI; rw [if_neg hn]
      have hkM : O.kMaiorI Dd s c s' = O.kMaior Dd s c s' := by
        unfold kMaiorI; rw [if_pos hpend]
      have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) := by
        rintro ⟨-, h⟩; obtain ⟨i, hi⟩ := hpend; exact h i hi
      have hkT : O.kMaiorI Dd s c s' = O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 := by
        rw [hkM, kMaior_eq_transK, if_neg hlink]
      have hTne : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 ≠ 0 := by rw [← hkT]; exact hz
      have hcT : O.condT Dd s.1 c s'.1 := by
        by_contra hn; apply hTne; unfold transK; rw [if_neg hn]
      have hval : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 = (O.pesoR Dd s.1 c s'.1 : ℂ) *
          Hmaj O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) := by
        unfold transK; rw [if_pos hcT]
      have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply hTne; rw [hval, h0]; simp
      have hHm : Hmaj O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
          (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) ≠ 0 := by
        intro h0; apply hTne; rw [hval, h0, mul_zero]
      obtain ⟨_, hD1, _, hdv, _, _, _⟩ := hcT
      have hsup := abs_lt_de_Hmaj hY hHm
      obtain ⟨i₀, ℓ₀, hiℓ⟩ := hpend
      have hlin := lin_de_pesoR s.1 c s'.1 hpR i₀ ℓ₀ hiℓ
      -- o termo (i₀, (a_{i₀}, ℓ₀)) da soma dupla vale 1
      have hdet9 : |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y := by
        obtain ⟨m, hm⟩ := hdv
        have hd0' : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
        rw [hm, Int.mul_ediv_cancel_left _ hd0'] at hsup
        rw [hm]; push_cast
        rw [abs_mul, abs_of_pos (by exact_mod_cast hd0 : (0 : ℝ) < d)]
        have := mul_le_mul_of_nonneg_left hsup.le (show (0 : ℝ) ≤ d by positivity)
        linarith
      have hsum1 : (1 : ℝ) ≤ ∑ i : O.J, ∑ q ∈ s.1.2.2, (if q.1 = bPos s'.1.2.1 c.1 i ∧
          (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
          Nat.Coprime s'.1.1.1 s'.1.1.2 ∧ linP (bPos s'.1.2.1 c.1 i) s'.1.1 = q.2
          then (1 : ℝ) else 0) := by
        have hterm : (if (s'.1.2.1 i₀ (c.1 i₀), ℓ₀).1 = bPos s'.1.2.1 c.1 i₀ ∧
            (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
            Nat.Coprime s'.1.1.1 s'.1.1.2 ∧
            linP (bPos s'.1.2.1 c.1 i₀) s'.1.1 = (s'.1.2.1 i₀ (c.1 i₀), ℓ₀).2
            then (1 : ℝ) else 0) = 1 := by
          rw [if_pos ⟨rfl, hdv, hdet9, (mem_SM s').2.2, hlin.symm⟩]
        calc (1 : ℝ) = (if (s'.1.2.1 i₀ (c.1 i₀), ℓ₀).1 = bPos s'.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s'.1.1.1 s'.1.1.2 ∧
              linP (bPos s'.1.2.1 c.1 i₀) s'.1.1 = (s'.1.2.1 i₀ (c.1 i₀), ℓ₀).2
              then (1 : ℝ) else 0) := hterm.symm
          _ ≤ ∑ q ∈ s.1.2.2, (if q.1 = bPos s'.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s'.1.1.1 s'.1.1.2 ∧ linP (bPos s'.1.2.1 c.1 i₀) s'.1.1 = q.2
              then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if q.1 = bPos s'.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s'.1.1.1 s'.1.1.2 ∧ linP (bPos s'.1.2.1 c.1 i₀) s'.1.1 = q.2
              then (1 : ℝ) else 0) (fun q _ => by split_ifs <;> norm_num) hiℓ
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ q ∈ s.1.2.2,
              (if q.1 = bPos s'.1.2.1 c.1 i ∧
              (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ |(detN s.1.1 s'.1.1 : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s'.1.1.1 s'.1.1.2 ∧ linP (bPos s'.1.2.1 c.1 i) s'.1.1 = q.2
              then (1 : ℝ) else 0))
              (fun i _ => Finset.sum_nonneg (fun q _ => by split_ifs <;> norm_num))
              (Finset.mem_univ i₀)
      rw [hkT, hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_pesoR_le H hV hD s.1 c s'.1 hD1
      have h2 := norm_Hmaj_le H.hL H.hA₀ hY (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))
      have hA0 : 0 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
          ∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i :=
        mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le))
      simp only [hG]
      calc |O.pesoR Dd s.1 c s'.1| * ‖Hmaj O.L O.A₀ O.Y
            (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖
          ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
              ∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i) *
            (16 * O.L ^ (3 * O.A₀) / O.Y) := mul_le_mul h1 h2 (norm_nonneg _) hA0
        _ = (1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
              ∏ i : O.J, fcB s.1.2.2 (s'.1.2.1 i (c.1 i)) / O.Vi i) *
            (16 * O.L ^ (3 * O.A₀) / O.Y) * 1 := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hA0 hL3)
    · -- a soma em (v', a)
      have hcount : ∀ a ∈ Afam O.α O.x O.J, ∑ v' ∈ O.caixaV Dd, ∑ i : O.J, ∑ q ∈ s.1.2.2,
          (if q.1 = a i ∧ (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
            Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2 then (1 : ℝ) else 0) ≤
          O.J.card * CntR O.Y Pmin := by
        intro a ha
        rw [Finset.sum_comm]
        calc ∑ i : O.J, ∑ v' ∈ O.caixaV Dd, ∑ q ∈ s.1.2.2,
              (if q.1 = a i ∧ (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
                Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2 then (1 : ℝ) else 0)
            ≤ ∑ _i : O.J, CntR O.Y Pmin := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [Finset.sum_comm]
              have hai : (a i).Prime := prime_of_mem_Pint ((mem_Afam.mp ha) i)
              have hq : ∀ q ∈ s.1.2.2, ∑ v' ∈ O.caixaV Dd,
                  (if q.1 = a i ∧ (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
                    Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2 then (1 : ℝ) else 0) ≤
                  if q.1 = a i then CntR O.Y Pmin else 0 := by
                intro q hqP
                by_cases hqa : q.1 = a i
                · rw [if_pos hqa]
                  have e : ∑ v' ∈ O.caixaV Dd,
                      (if q.1 = a i ∧ (d : ℤ) ∣ detN s.1.1 v' ∧
                        |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
                        Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2 then (1 : ℝ) else 0) =
                      (((O.caixaV Dd).filter (fun v' => (d : ℤ) ∣ detN s.1.1 v' ∧
                        |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
                        Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2)).card : ℝ) := by
                    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl (fun v' _ => ?_)
                    simp only [hqa, true_and]
                    split_ifs <;> simp
                  rw [e]
                  have hnot : ∀ i' j, a i ≠ s.1.2.1 i' j := by
                    intro i' j h
                    exact hcons.1 q hqP i' j (by rw [hqa]; exact h)
                  exact hconta c (a i) q.2 hai (hPmin i i.2 (a i) ((mem_Afam.mp ha) i))
                    (hnd c (a i) hai hnot)
                · rw [if_neg hqa]
                  apply le_of_eq
                  refine Finset.sum_eq_zero (fun v' _ => ?_)
                  rw [if_neg (fun h => hqa h.1)]
              calc ∑ q ∈ s.1.2.2, ∑ v' ∈ O.caixaV Dd,
                    (if q.1 = a i ∧ (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
                      Nat.Coprime v'.1 v'.2 ∧ linP (a i) v' = q.2 then (1 : ℝ) else 0)
                  ≤ ∑ q ∈ s.1.2.2, (if q.1 = a i then CntR O.Y Pmin else 0) :=
                    Finset.sum_le_sum hq
                _ = ((s.1.2.2.filter (fun q => q.1 = a i)).card : ℝ) * CntR O.Y Pmin := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                _ ≤ 1 * CntR O.Y Pmin := by
                    apply mul_le_mul_of_nonneg_right _ hCnt
                    have hle : (s.1.2.2.filter (fun q => q.1 = a i)).card ≤ 1 := by
                      apply Finset.card_le_one.mpr
                      intro q hq q' hq'
                      have h1 := (Finset.mem_filter.mp hq)
                      have h2 := (Finset.mem_filter.mp hq')
                      exact hcons.2 q h1.1 q' h2.1 (h1.2.trans h2.2.symm)
                    exact_mod_cast hle
                _ = CntR O.Y Pmin := one_mul _
          _ = O.J.card * CntR O.Y Pmin := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [Finset.sum_product, Finset.sum_comm]
      calc ∑ a ∈ Afam O.α O.x O.J, ∑ v' ∈ O.caixaV Dd, G (v', a)
          ≤ ∑ a ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
              (∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
              (O.J.card * CntR O.Y Pmin) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            simp only [hG]
            have hA0 : 0 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
                (∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
              mul_nonneg (mul_nonneg (by positivity)
                (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
                hL3
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hcount a ha) hA0
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
              (O.J.card * CntR O.Y Pmin) *
              ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            ring
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
              (O.J.card * CntR O.Y Pmin) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
            mul_le_mul_of_nonneg_left hpres
              (mul_nonneg (mul_nonneg (by positivity) hL3) (mul_nonneg (by positivity) hCnt))
        _ = _ := by ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kMaiorI Dd s c s'‖
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
          ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
          ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp

open Classical in
/-- **A coluna da aresta maior sem promoção** (Lichtman (11.14), aresta invertida): o primo guardado
fixa a reta da fonte módulo ele; a contagem `CntR` substitui a crua. -/
theorem coluna_maiorS {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {Pmin : ℝ} (hP0 : 0 < Pmin)
    (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ)) (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kMaiorS Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      2 ^ O.J.card * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
  have hY := H.hY
  have hL3 : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := by
    have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hCnt := CntR_nonneg hY.le hP0
  set Cb : ℝ := (1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i) with hCb
  have hCb0 : 0 ≤ Cb := mul_nonneg (by positivity)
    (Finset.prod_nonneg (fun (i : O.J) _ => by have := hV i i.2; positivity))
  have hRHS0 : 0 ≤ 2 ^ O.J.card * Cb * ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) :=
    mul_nonneg (mul_nonneg (by positivity) hCb0) (mul_nonneg hL3 (mul_nonneg (by positivity) hCnt))
  by_cases hgood : O.bomL (s'.1.1, s'.1.2.1)
  swap
  · have h0 : ∀ s c, O.kMaiorS Dd s c s' = 0 := by
      intro s c
      have := norm_kMaiorS_le s c s'
      have h2 : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 = 0 := by
        unfold transK; rw [if_neg (fun h => hgood h.2.2.2.2.2.2)]
      rw [h2, norm_zero] at this
      exact norm_le_zero_iff.mp this
    simp only [h0, norm_zero, zero_mul, zero_div, Finset.sum_const_zero]
    exact hRHS0
  have hm' := medM_pos HS hV s'
  have hv'cop := (mem_SM s').2.2
  have hcons' := consist_SM s'
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s'.1.1.1 := by
    have := SM_caixa s'
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hx0 : 1 ≤ s'.1.1.1 := le_trans hX1 hXv
  have hPB : s'.1.2.2.card ≤ B := by
    have := (mem_SM s').2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  have hcx := caixaV_limites hDYM
  -- p ∤ d para um primo fora da tupla do alvo
  have hnd : ∀ (c : O.Escolha) (p : ℕ), p.Prime → (∀ i j, p ≠ s'.1.2.1 i j) →
      ¬ (p : ℤ) ∣ ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) := by
    intro c p hp hpt hdv
    have hdv' : p ∣ prodTup (dPos s'.1.2.1 c.1) := Int.natCast_dvd_natCast.mp hdv
    unfold prodTup at hdv'
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdv'
    obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hi
    have hq : (dPos s'.1.2.1 c.1 i j).Prime := by
      have := (mem_Tup.mp (dPos_mem_Tup (mem_SM s').1 c.1) i).1 j
      exact prime_of_mem_Pint this
    have heq : p = dPos s'.1.2.1 c.1 i j := (Nat.prime_dvd_prime_iff_eq hp hq).mp hj
    apply hpt i ((c.1 i).succAbove j)
    rw [heq]
    have := ins_apply_succAbove c.1 (bPos s'.1.2.1 c.1) (dPos s'.1.2.1 c.1) i j
    rw [ins_bPos_dPos] at this
    exact this.symm
  -- a contagem numa reta, relativa ao alvo
  have hconta : ∀ (c : O.Escolha) (p ℓ : ℕ), p.Prime → Pmin ≤ (p : ℝ) →
      ¬ (p : ℤ) ∣ ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) →
      (((O.caixaV Dd).filter (fun v => ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣ detN v s'.1.1 ∧
        |(detN v s'.1.1 : ℝ)| ≤ 9 * (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y ∧
        Nat.Coprime v.1 v.2 ∧ linP p v = ℓ)).card : ℝ) ≤ CntR O.Y Pmin := by
    intro c p ℓ hp hpP hpd
    have hd0 : 0 < prodTup (dPos s'.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s').1 c.1)
    set T := (O.caixaV Dd).filter (fun v => ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣
      detN v s'.1.1 ∧ |(detN v s'.1.1 : ℝ)| ≤ 9 * (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y ∧
      Nat.Coprime v.1 v.2) with hT
    have hsub : (O.caixaV Dd).filter (fun v => ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣
        detN v s'.1.1 ∧ |(detN v s'.1.1 : ℝ)| ≤ 9 * (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y ∧
        Nat.Coprime v.1 v.2 ∧ linP p v = ℓ) ⊆
        T.filter (fun v => (p : ℤ) ∣ coefA p ℓ * v.1 + coefB p ℓ * v.2) := by
      intro v hv
      obtain ⟨hvc, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvc, h1, h2, h3⟩,
        linP_cong hp (nao_dvd_ambos hp h3) h4⟩
    have hTp : ∀ v ∈ T, ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣ detN s'.1.1 v ∧
        |(detN s'.1.1 v : ℝ)| ≤ 16 * (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y ∧
        (v.1 : ℝ) ≤ 16 * s'.1.1.1 := by
      intro v hv
      obtain ⟨hvc, h1, h2, _⟩ := Finset.mem_filter.mp hv
      refine ⟨?_, ?_, ?_⟩
      · rw [detN_anti]; exact dvd_neg.mpr h1
      · rw [detN_anti]; push_cast; rw [abs_neg]
        have : (0 : ℝ) ≤ (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y := by positivity
        linarith
      · have h5 := (hcx v hvc).2
        have h6 : v.1 ≤ 16 * s'.1.1.1 := by omega
        exact_mod_cast h6
    have hcr := conta_reta hY1 hd0 hx0 hv'cop (hgood.1 c.1) (le_refl 16) T hTp hp hpd
      (coef_nao_dvd hp ℓ)
    have hnum : (0 : ℝ) ≤ 48 * 16 ^ 2 * O.Y + 8 * 16 * O.Y ^ (1 / 2 : ℝ) +
        6 * 16 * O.Y ^ (0.8 : ℝ) + 1 := by
      have h1 := Real.rpow_nonneg hY.le (1 / 2 : ℝ)
      have h2 := Real.rpow_nonneg hY.le (0.8 : ℝ)
      positivity
    calc (((O.caixaV Dd).filter (fun v => ((prodTup (dPos s'.1.2.1 c.1) : ℕ) : ℤ) ∣
          detN v s'.1.1 ∧ |(detN v s'.1.1 : ℝ)| ≤ 9 * (prodTup (dPos s'.1.2.1 c.1) : ℕ) * O.Y ∧
          Nat.Coprime v.1 v.2 ∧ linP p v = ℓ)).card : ℝ)
        ≤ ((T.filter (fun v => (p : ℤ) ∣ coefA p ℓ * v.1 + coefB p ℓ * v.2)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := hcr
      _ ≤ CntR O.Y Pmin := by
          unfold CntR
          have := div_le_div_of_nonneg_left hnum hP0 hpP
          linarith
  have hsomaI : ∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i = ∏ i : O.J, (1 + 1 / O.Vi i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kMaiorS Dd s c s'‖ * O.medM s.1 /
      O.medM s'.1 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * Cb *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
    intro c
    set v' := s'.1.1 with hv'
    set P' := s'.1.2.2 with hP'
    set d := prodTup (dPos s'.1.2.1 c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s').1 c.1)
    set Φ : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J → ℝ := fun y =>
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (y.2.1 i, ℓ) ∈ P' then (1 : ℝ) else 0)
        else O.nuP (y.2.1 i))) * (16 * O.L ^ (3 * O.A₀) / O.Y) *
      ∑ i ∈ c.2, ∑ q ∈ P', (if q.1 = y.2.1 i ∧ (d : ℤ) ∣ detN y.1 v' ∧
        |(detN y.1 v' : ℝ)| ≤ 9 * d * O.Y ∧ Nat.Coprime y.1.1 y.1.2 ∧
        linP (y.2.1 i) y.1 = q.2 then (1 : ℝ) else 0) with hΦ
    have hpre0 : ∀ y : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J,
        0 ≤ (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
        (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (y.2.1 i, ℓ) ∈ P' then (1 : ℝ) else 0)
          else O.nuP (y.2.1 i))) := by
      intro y
      apply mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
        have := hV i i.2; positivity)))
      exact Finset.prod_nonneg (fun i _ => by
        split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
    have hΦ0 : ∀ y, 0 ≤ Φ y := by
      intro y
      simp only [hΦ]
      apply mul_nonneg (mul_nonneg (hpre0 y) hL3)
      exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun q _ => by split_ifs <;> norm_num))
    refine (soma_fontes_abst s' c
      (fun s => ‖O.kMaiorS Dd s c s'‖ * O.medM s.1 / O.medM s'.1) ?_ ?_ Φ hΦ0 ?_).trans ?_
    · intro s; have := medM_pos HS hV s; positivity
    · intro s h
      have hne : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        have := norm_kMaiorS_le s c s'
        rw [h0, norm_zero] at this
        rw [le_antisymm this (norm_nonneg _), zero_mul, zero_div]
      unfold transK at hne
      split_ifs at hne with hcT
      · have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by intro h0; apply hne; rw [h0]; simp
        exact ⟨hcT.1, hcT.2.2.2.2.1, lin_de_pesoR s.1 c s'.1 hpR⟩
      · exact absurd rfl hne
    · intro s
      by_cases hz : O.kMaiorS Dd s c s' = 0
      · rw [hz, norm_zero, zero_mul, zero_div]; exact hΦ0 _
      have hnp : ¬ ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 := by
        intro h; apply hz; unfold kMaiorS; rw [if_pos h]
      have hS : c.2.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty] at hn
        apply hz
        unfold kMaiorS kMaior
        rw [if_neg hnp, if_pos ⟨hn, fun i hi => hnp ⟨i, hi⟩⟩]
      have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) := by
        rintro ⟨h, -⟩; rw [h] at hS; exact Finset.not_nonempty_empty hS
      have hkT : O.kMaiorS Dd s c s' = O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 := by
        unfold kMaiorS; rw [if_neg hnp, kMaior_eq_transK, if_neg hlink]
      have hTne : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 ≠ 0 := by rw [← hkT]; exact hz
      have hcT : O.condT Dd s.1 c s'.1 := by
        by_contra hn; apply hTne; unfold transK; rw [if_neg hn]
      have hval : O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1 = (O.pesoR Dd s.1 c s'.1 : ℂ) *
          Hmaj O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) := by
        unfold transK; rw [if_pos hcT]
      have hHm : Hmaj O.L O.A₀ O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
          (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) ≠ 0 := by
        intro h0; apply hTne; rw [hval, h0, mul_zero]
      have hcp := coluna_pesoR H HS hV hD s s' c hcT
      obtain ⟨hc, _, _, hdv0, hm, _, _⟩ := hcT
      have hdt : dPos s'.1.2.1 c.1 = dPos s.1.2.1 c.1 := hc.1
      have hdv : (d : ℤ) ∣ detN s.1.1 v' := by rw [hd, hdt]; exact hdv0
      have hsup := abs_lt_de_Hmaj hY hHm
      rw [show (prodTup (dPos s.1.2.1 c.1) : ℤ) = (d : ℤ) by rw [hd, hdt]] at hsup
      have hdet9 : |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y := by
        obtain ⟨m, hm'⟩ := hdv
        have hd0' : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
        rw [hm', Int.mul_ediv_cancel_left _ hd0'] at hsup
        rw [hm']; push_cast
        rw [abs_mul, abs_of_pos (by exact_mod_cast hd0 : (0 : ℝ) < d)]
        have := mul_le_mul_of_nonneg_left hsup.le (show (0 : ℝ) ≤ d by positivity)
        linarith
      obtain ⟨i₀, hi₀⟩ := hS
      have hq₀ : (s.1.2.1 i₀ (c.1 i₀), linP (s.1.2.1 i₀ (c.1 i₀)) s.1.1) ∈ P' := by
        rw [hP', hm]
        unfold memNova
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₀, hi₀, rfl⟩)
      have hsum1 : (1 : ℝ) ≤ ∑ i ∈ c.2, ∑ q ∈ P', (if q.1 = bPos s.1.2.1 c.1 i ∧
          (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
          Nat.Coprime s.1.1.1 s.1.1.2 ∧ linP (bPos s.1.2.1 c.1 i) s.1.1 = q.2
          then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = (if (s.1.2.1 i₀ (c.1 i₀), linP (s.1.2.1 i₀ (c.1 i₀)) s.1.1).1 =
              bPos s.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s.1.1.1 s.1.1.2 ∧ linP (bPos s.1.2.1 c.1 i₀) s.1.1 =
                (s.1.2.1 i₀ (c.1 i₀), linP (s.1.2.1 i₀ (c.1 i₀)) s.1.1).2
              then (1 : ℝ) else 0) := by
              rw [if_pos ⟨rfl, hdv, hdet9, (mem_SM s).2.2, rfl⟩]
          _ ≤ ∑ q ∈ P', (if q.1 = bPos s.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s.1.1.1 s.1.1.2 ∧ linP (bPos s.1.2.1 c.1 i₀) s.1.1 = q.2
              then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun q => if q.1 = bPos s.1.2.1 c.1 i₀ ∧
              (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s.1.1.1 s.1.1.2 ∧ linP (bPos s.1.2.1 c.1 i₀) s.1.1 = q.2
              then (1 : ℝ) else 0) (fun q _ => by split_ifs <;> norm_num) hq₀
          _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ q ∈ P', (if q.1 = bPos s.1.2.1 c.1 i ∧
              (d : ℤ) ∣ detN s.1.1 v' ∧ |(detN s.1.1 v' : ℝ)| ≤ 9 * d * O.Y ∧
              Nat.Coprime s.1.1.1 s.1.1.2 ∧ linP (bPos s.1.2.1 c.1 i) s.1.1 = q.2
              then (1 : ℝ) else 0))
              (fun i _ => Finset.sum_nonneg (fun q _ => by split_ifs <;> norm_num)) hi₀
      rw [hkT, hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 := norm_Hmaj_le H.hL H.hA₀ hY (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))
      have hpre := hpre0 (s.1.1, bPos s.1.2.1 c.1,
        Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2))
      simp only [hΦ]
      calc |O.pesoR Dd s.1 c s'.1| * ‖Hmaj O.L O.A₀ O.Y
            (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ * O.medM s.1 / O.medM s'.1
          = (|O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1) * ‖Hmaj O.L O.A₀ O.Y
            (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ := by ring
        _ ≤ ((1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
              (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
                1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then
                (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
                else O.nuP (s.1.2.1 i (c.1 i))))) * (16 * O.L ^ (3 * O.A₀) / O.Y) :=
            mul_le_mul hcp h2 (norm_nonneg _) hpre
        _ = ((1 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
              (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
                1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then
                (if ∃ ℓ, (s.1.2.1 i (c.1 i), ℓ) ∈ s'.1.2.2 then (1 : ℝ) else 0)
                else O.nuP (s.1.2.1 i (c.1 i))))) * (16 * O.L ^ (3 * O.A₀) / O.Y) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum1 (mul_nonneg hpre hL3)
    · -- as somas
      have hcount : ∀ bb ∈ Afam O.α O.x O.J, ∑ v ∈ O.caixaV Dd, ∑ i ∈ c.2, ∑ q ∈ P',
          (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
            Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0) ≤
          O.J.card * CntR O.Y Pmin := by
        intro bb hbb
        rw [Finset.sum_comm]
        calc ∑ i ∈ c.2, ∑ v ∈ O.caixaV Dd, ∑ q ∈ P',
              (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0)
            ≤ ∑ _i ∈ c.2, CntR O.Y Pmin := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              rw [Finset.sum_comm]
              have hbi : (bb i).Prime := prime_of_mem_Pint ((mem_Afam.mp hbb) i)
              have hq : ∀ q ∈ P', ∑ v ∈ O.caixaV Dd,
                  (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                    Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0) ≤
                  if q.1 = bb i then CntR O.Y Pmin else 0 := by
                intro q hqP
                by_cases hqa : q.1 = bb i
                · rw [if_pos hqa]
                  have e : ∑ v ∈ O.caixaV Dd,
                      (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                        Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0) =
                      (((O.caixaV Dd).filter (fun v => (d : ℤ) ∣ detN v v' ∧
                        |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                        Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2)).card : ℝ) := by
                    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl (fun v _ => ?_)
                    simp only [hqa, true_and]
                    split_ifs <;> simp
                  rw [e]
                  have hnot : ∀ i' j, bb i ≠ s'.1.2.1 i' j := by
                    intro i' j h
                    exact hcons'.1 q hqP i' j (by rw [hqa]; exact h)
                  exact hconta c (bb i) q.2 hbi (hPmin i i.2 (bb i) ((mem_Afam.mp hbb) i))
                    (hnd c (bb i) hbi hnot)
                · rw [if_neg hqa]
                  apply le_of_eq
                  refine Finset.sum_eq_zero (fun v _ => ?_)
                  rw [if_neg (fun h => hqa h.1)]
              calc ∑ q ∈ P', ∑ v ∈ O.caixaV Dd,
                    (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                      Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0)
                  ≤ ∑ q ∈ P', (if q.1 = bb i then CntR O.Y Pmin else 0) := Finset.sum_le_sum hq
                _ = ((P'.filter (fun q => q.1 = bb i)).card : ℝ) * CntR O.Y Pmin := by
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                _ ≤ 1 * CntR O.Y Pmin := by
                    apply mul_le_mul_of_nonneg_right _ hCnt
                    have hle : (P'.filter (fun q => q.1 = bb i)).card ≤ 1 := by
                      apply Finset.card_le_one.mpr
                      intro q hq q' hq'
                      have h1 := (Finset.mem_filter.mp hq)
                      have h2 := (Finset.mem_filter.mp hq')
                      exact hcons'.2 q h1.1 q' h2.1 (h1.2.trans h2.2.symm)
                    exact_mod_cast hle
                _ = CntR O.Y Pmin := one_mul _
          _ = (c.2.card : ℝ) * CntR O.Y Pmin := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ O.J.card * CntR O.Y Pmin := by
              apply mul_le_mul_of_nonneg_right _ hCnt
              have : c.2.card ≤ O.J.card := by
                calc c.2.card ≤ (Finset.univ : Finset O.J).card := Finset.card_le_univ _
                  _ = O.J.card := by rw [Finset.card_univ, Fintype.card_coe]
              exact_mod_cast this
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
      set K0 : ℝ := (16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin) with hK0
      have hK00 : 0 ≤ K0 := mul_nonneg hL3 (mul_nonneg (by positivity) hCnt)
      calc ∑ y ∈ O.caixaV Dd ×ˢ (Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (Finset O.J))), Φ y
          = ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J, ∑ v ∈ O.caixaV Dd, Φ (v, bb, I) := by
            rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product, Finset.sum_comm]
        _ ≤ ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J,
              (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ I, 1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                else O.nuP (bb i))) * K0 := by
            refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun bb hbb => ?_))
            have hA := hpre0 ((0, 0), bb, I)
            simp only at hA
            have e := Finset.mul_sum (O.caixaV Dd) (fun v => ∑ i ∈ c.2, ∑ q ∈ P',
                (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧ |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧
                  Nat.Coprime v.1 v.2 ∧ linP (bb i) v = q.2 then (1 : ℝ) else 0))
              ((1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ I, 1 / O.Vi i) *
                (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                  else O.nuP (bb i))) * (16 * O.L ^ (3 * O.A₀) / O.Y))
            calc ∑ v ∈ O.caixaV Dd, Φ (v, bb, I)
                = ∑ v ∈ O.caixaV Dd, ((1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ I, 1 / O.Vi i) *
                    (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                      else O.nuP (bb i))) * (16 * O.L ^ (3 * O.A₀) / O.Y)) *
                    ∑ i ∈ c.2, ∑ q ∈ P', (if q.1 = bb i ∧ (d : ℤ) ∣ detN v v' ∧
                      |(detN v v' : ℝ)| ≤ 9 * d * O.Y ∧ Nat.Coprime v.1 v.2 ∧
                      linP (bb i) v = q.2 then (1 : ℝ) else 0) := rfl
              _ = _ := e.symm
              _ ≤ ((1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ I, 1 / O.Vi i) *
                    (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                      else O.nuP (bb i))) * (16 * O.L ^ (3 * O.A₀) / O.Y)) *
                    (O.J.card * CntR O.Y Pmin) :=
                  mul_le_mul_of_nonneg_left (hcount bb hbb) (mul_nonneg hA hL3)
              _ = _ := by rw [hK0]; ring
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * K0 *
              ((∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i) *
                ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
                  (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun bb _ => ?_)
            ring
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * K0 *
              ((∏ i : O.J, (1 + 1 / O.Vi i)) * (1 + (B : ℝ)) ^ O.J.card) := by
            rw [hsomaI]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) hK00)
            apply mul_le_mul_of_nonneg_left hsomab
            exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * Cb * K0 := by rw [hCb]; ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kMaiorS Dd s c s'‖ * O.medM s.1 / O.medM s'.1
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * Cb *
          ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * Cb * ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)) := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp


/-! ## 4. A norma da parte maior -/

theorem soma_Hmaj_Icc {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) (a b : ℤ) :
    ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmaj L A₀ Y k a b‖ ≤
      ((Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉).card : ℝ) * (16 * L ^ (3 * A₀) / Y) := by
  calc ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmaj L A₀ Y k a b‖
      ≤ ∑ _k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, 16 * L ^ (3 * A₀) / Y :=
        Finset.sum_le_sum (fun k _ => norm_Hmaj_le hL hA hY k a b)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem soma_Hmaj_Icc_neg {L A₀ Y : ℝ} (hL : 1 ≤ L) (hA : 0 < A₀) (hY : 0 < Y) (a b : ℤ) :
    ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmaj L A₀ Y (-k) a b‖ ≤
      ((Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉).card : ℝ) * (16 * L ^ (3 * A₀) / Y) := by
  calc ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Hmaj L A₀ Y (-k) a b‖
      ≤ ∑ _k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, 16 * L ^ (3 * A₀) / Y :=
        Finset.sum_le_sum (fun k _ => norm_Hmaj_le hL hA hY (-k) a b)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- **A norma da parte maior das arestas ligadas** (Lichtman (11.14)): por Schur, a parte com
promoção tem linha pequena (reta do primo que volta) e coluna crua; a parte só com primos guardados
tem linha crua e coluna pequena (reta do primo guardado). -/
theorem norma_maior {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {Pmin : ℝ} (hP0 : 0 < Pmin)
    (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ)) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.kMaior Dd s c s') u) ≤
      2 * ((2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
              ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin))) *
            (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
              (16 * O.L ^ (3 * O.A₀) / O.Y))) *
              ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) +
          (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
              (16 * O.L ^ (3 * O.A₀) / O.Y))) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
            (2 ^ O.J.card * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) *
              ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin)))) *
        norma2 (fun s => O.medM s.1) u := by
  have hY := H.hY
  have hm : ∀ s : O.SM Dd B, 0 < O.medM s.1 := fun s => medM_pos HS hV s
  have hHs : ∀ t a b, Hmaj O.L O.A₀ O.Y t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y :=
    fun t a b h => abs_lt_de_Hmaj hY h
  have hL3 : 0 ≤ 16 * O.L ^ (3 * O.A₀) / O.Y := by
    have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith [H.hL]) _
    positivity
  have hCnt := CntR_nonneg hY.le hP0
  have hprodB : 0 ≤ ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hprod1 : 0 ≤ ∏ i : O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  -- a parte com promoção
  have hI : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kMaiorI Dd s c s') u) ≤
      (2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin))) *
      (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
        (16 * O.L ^ (3 * O.A₀) / O.Y))) *
        ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) *
      norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _
      (mul_nonneg (mul_nonneg (by positivity) hprodB) (mul_nonneg hL3
        (mul_nonneg (by positivity) hCnt))) ?_ ?_ u
    · intro s
      simp only [mul_one]
      exact linha_maiorI H HS hV hD hDYM hY1 hP0 hPmin s
    · intro s'
      simp only [mul_one]
      calc ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kMaiorI Dd s c s'‖ * O.medM s.1 / O.medM s'.1
          ≤ ∑ s : O.SM Dd B, ∑ c : O.Escolha,
              ‖O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 := by
            refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun c _ => ?_))
            apply div_le_div_of_nonneg_right _ (hm s').le
            exact mul_le_mul_of_nonneg_right (norm_kMaiorI_le s c s') (hm s).le
        _ ≤ _ := coluna_transK H HS hV hD hDYM (Hmaj O.L O.A₀ O.Y) hHs
            (fun a b => soma_Hmaj_Icc_neg H.hL H.hA₀ hY a b) s'
  -- a parte só com primos guardados
  have hS : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kMaiorS Dd s c s') u) ≤
      (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
        (16 * O.L ^ (3 * O.A₀) / O.Y))) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
      (2 ^ O.J.card * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) *
        ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin))) *
      norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _
      (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num)
        (mul_nonneg (by positivity) hL3))) hprodB) ?_ ?_ u
    · intro s
      simp only [mul_one]
      calc ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kMaiorS Dd s c s'‖
          ≤ ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transK (Hmaj O.L O.A₀ O.Y) Dd s.1 c s'.1‖ :=
            Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ => norm_kMaiorS_le s c s'))
        _ ≤ _ := linha_transK H HS hV hD hDYM (Hmaj O.L O.A₀ O.Y) hHs
            (fun a b => soma_Hmaj_Icc H.hL H.hA₀ hY a b) s
    · intro s'
      simp only [mul_one]
      exact coluna_maiorS H HS hV hD hDYM hY1 hP0 hPmin s'
  -- soma
  have hsplit : ∀ s, opK (fun s c s' => O.kMaior Dd s c s') u s =
      ∑ j : Fin 2, ![opK (fun s c s' => O.kMaiorI Dd s c s') u s,
        opK (fun s c s' => O.kMaiorS Dd s c s') u s] j := by
    intro s
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    unfold opK
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only []
    rw [kMaior_IS]; ring
  unfold norma2
  simp_rw [hsplit]
  have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) (fun s => (hm s).le)
    (Finset.univ : Finset (Fin 2))
    (fun j s => ![opK (fun s c s' => O.kMaiorI Dd s c s') u s,
        opK (fun s c s' => O.kMaiorS Dd s c s') u s] j)
  refine hcs.trans ?_
  rw [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 := hI u
  have h2 := hS u
  unfold norma2 at h1 h2
  push_cast
  nlinarith [h1, h2]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.linha_maiorI
#print axioms H1Lichtman.DadosOp.coluna_maiorS
#print axioms H1Lichtman.DadosOp.norma_maior
