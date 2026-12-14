/-
# A coluna da parte crua, a norma da parte crua e a hipótese hK explícita   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Fecha a hipótese hK de `momento_medio_le` (norma assinada
  da aresta média): Lichtman (11.13) para a parte crua das arestas ligadas (a parte sem promoção pela
  adjunta) e a soma (11.15) com a aresta limpa (11.11) e a parte maior (11.14).

DEFINIÇÕES
  condBS σ' c v b = c.2 não vazio, v primitivo, det(v', v) = 2(d_l·∏b − ∏t'), (b_i, reta de v mod b_i)
  guardado no alvo para i ∈ c.2, b fora da tupla do alvo;  admBS = algum v da caixa cumpre condBS.
  wS P' S b = ∏_i ([b_i guardado] se i ∈ S, ν(b_i) se não).
  rhoLimpa, rhoBruto, rhoMaior = os quadrados das normas de `norma_limpa`, `norma_bruto`, `norma_maior`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `bPos_fora_alvo` : o primo que sai não está na tupla do alvo.
  * `peso_S` : wS ≤ [b_I guardados]·peso(T_f).
  * `pont_brutoS` : |kBrutoS|·m(s)/m(s') ≤ (nA+1)^{−k}·wS·[condBS] (quando nenhum primo volta).
  * `coluna_brutoS` : Σ_{s, c} |kBrutoS(s, c, s')|·m(s)/m(s') ≤ 2^k·16·(2B/(nA+1)^k + (1+B)^k e^{−Λ/4}).
  * `norma_bruto` : ‖E^{ligada, crua}‖²_{L²(m)} ≤ rhoBruto B Λ.
  * `hK_explicita` : ‖E‖²_{L²(m)} ≤ 3(rhoLimpa N Ξ + rhoBruto B Λ + rhoMaior B Pmin), isto é, a hipótese hK
    de `momento_medio_le` com ρ² = 3(ρ_limpa + ρ_crua + ρ_maior).

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0, DYM ≥ 1, Y ≥ 1, N ≥ 1, Ξ > 0, 1/(N+1) + Ξ/Y ≤ raio (aresta limpa),
    Pmin > 0 abaixo dos primos dos intervalos, e Λ com 1 ≤ Λ ≤ λ_i para todo i ∈ J.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1), (6.1), (9.16), (11.11)–(11.15); Pmin = e^{λ_1}, Λ = λ_1 = (log x)^α.
-/
import H13CruaLinha
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Definições do lado da fonte -/

section defsS
variable (O : DadosOp)

/-- A condição de uma fonte `(v, b)` da parte crua sem promoção, na escolha `c`, para o alvo `σ'`. -/
def condBS (σ' : O.EstM) (c : O.Escolha) (v : ℕ × ℕ) (b : O.J → ℕ) : Prop :=
  c.2.Nonempty ∧ Nat.Coprime v.1 v.2 ∧
    detN σ'.1 v = 2 * (((prodTup (dPos σ'.2.1 c.1) * aProd b : ℕ) : ℤ) - (prodTup σ'.2.1 : ℤ)) ∧
    (∀ i ∈ c.2, (b i, linP (b i) v) ∈ σ'.2.2) ∧ (∀ i j, b i ≠ σ'.2.1 i j)

/-- A admissibilidade de `(l, b)` para o conjunto guardado `S`. -/
def admBS (Dd : ℝ) (σ' : O.EstM) (S : Finset O.J) (l : O.J → Fin (O.nA + 1)) (b : O.J → ℕ) : Prop :=
  ∃ v ∈ O.caixaV Dd, O.condBS σ' (l, S) v b

open Classical in
/-- O peso de `b` na coluna: os guardados pela reta, os outros por `ν`. -/
noncomputable def wS (P' : Finset (ℕ × ℕ)) (S : Finset O.J) (b : O.J → ℕ) : ℝ :=
  ∏ i : O.J, (if i ∈ S then (if ∃ ℓ, (b i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (b i))

end defsS

theorem wS_nonneg (hV : ∀ i ∈ O.J, 0 < O.Vi i) (P' : Finset (ℕ × ℕ)) (S : Finset O.J)
    (b : O.J → ℕ) : 0 ≤ O.wS P' S b := by
  classical
  unfold wS
  exact Finset.prod_nonneg (fun i _ => by split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)

theorem bPos_fora_alvo {t t' : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    {l : O.J → Fin (O.nA + 1)} (hc : compat l t t') : ∀ i j, bPos t l i ≠ t' i j := by
  intro i j heq
  rcases Fin.eq_self_or_eq_succAbove (l i) j with hj | ⟨j', hj⟩
  · rw [hj] at heq
    exact hc.2 i (l i) heq.symm
  · have e1 : t' i j = dPos t' l i j' := by
      rw [hj, ← ins_apply_succAbove l (bPos t' l) (dPos t' l) i j', ins_bPos_dPos]
    rw [e1, hc.1] at heq
    exact bPos_fora ht l i j' heq.symm

open Classical in
/-- **O peso da coluna** separado em guardados (indicador da reta) e não guardados (`w_i`). -/
theorem peso_S (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (P' : Finset (ℕ × ℕ)) (S : Finset O.J)
    {I' : Finset ℕ} (hIJ : I' ⊆ O.J) (hmem : ∀ i : O.J, i.1 ∈ I' ↔ i ∈ S)
    {Q : Finset ℕ} (hQ : ∀ p, p ∈ Q ↔ ∃ ℓ, (p, ℓ) ∈ P') {b : O.J → ℕ}
    (hb : b ∈ Afam O.α O.x O.J) :
    O.wS P' S b ≤ (if ∀ i ∈ I', aExt b i ∈ Q then O.pesoTf I' (O.tfv I' b) else 0) := by
  unfold wS
  by_cases hQc : ∀ i ∈ I', aExt b i ∈ Q
  · rw [if_pos hQc]
    have e1 : ∏ i : O.J, (if i ∈ S then (if ∃ ℓ, (b i, ℓ) ∈ P' then (1 : ℝ) else 0)
        else O.nuP (b i)) = ∏ j ∈ O.J, (if j ∈ I' then (1 : ℝ) else O.nuP (aExt b j)) := by
      rw [← Finset.prod_coe_sort O.J (fun j => if j ∈ I' then (1 : ℝ) else O.nuP (aExt b j))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hiS : i ∈ S
      · have hiI : i.1 ∈ I' := (hmem i).mpr hiS
        have hex : ∃ ℓ, (b i, ℓ) ∈ P' := by
          have := (hQ _).mp (hQc _ hiI)
          rwa [aExt_val] at this
        rw [if_pos hiS, if_pos hex, if_pos hiI]
      · have hiI : i.1 ∉ I' := fun h => hiS ((hmem i).mp h)
        rw [if_neg hiS, if_neg hiI, aExt_val]
    have e2 : O.pesoTf I' (O.tfv I' b) = ∏ j ∈ O.J \ I', O.wP j (aExt b j) := by
      unfold pesoTf tfv
      exact Finset.prod_coe_sort (O.J \ I') (fun j => O.wP j (aExt b j))
    rw [e1, e2, ← Finset.prod_sdiff hIJ]
    have h1 : ∏ j ∈ I', (if j ∈ I' then (1 : ℝ) else O.nuP (aExt b j)) = 1 :=
      Finset.prod_eq_one (fun j hj => by rw [if_pos hj])
    have h2 : ∏ j ∈ O.J \ I', (if j ∈ I' then (1 : ℝ) else O.nuP (aExt b j)) ≤
        ∏ j ∈ O.J \ I', O.wP j (aExt b j) := by
      apply Finset.prod_le_prod₀
      · intro j hj
        rw [if_neg (Finset.mem_sdiff.mp hj).2]
        exact nuP_nonneg hV _
      · intro j hj
        obtain ⟨hjJ, hjI⟩ := Finset.mem_sdiff.mp hj
        rw [if_neg hjI]
        apply nuP_le_wP HS hV hjJ
        rw [show aExt b j = b ⟨j, hjJ⟩ from aExt_val b ⟨j, hjJ⟩]
        exact mem_Afam.mp hb ⟨j, hjJ⟩
    rw [h1, mul_one]
    exact h2
  · rw [if_neg hQc]
    push Not at hQc
    obtain ⟨j, hjI, hjQ⟩ := hQc
    have hjJ := hIJ hjI
    have hiS : (⟨j, hjJ⟩ : O.J) ∈ S := (hmem ⟨j, hjJ⟩).mp hjI
    apply le_of_eq
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨j, hjJ⟩ : O.J))
    rw [if_pos hiS, if_neg]
    intro hex
    apply hjQ
    rw [hQ]
    rw [show aExt b j = b ⟨j, hjJ⟩ from aExt_val b ⟨j, hjJ⟩]
    exact hex

/-! ## 2. A cota pontual da coluna -/

open Classical in
theorem pont_brutoS {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha)
    (s' : O.SM Dd B) :
    ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      (if Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) = ∅ then
        1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 (bPos s.1.2.1 c.1) *
          (if O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) then 1 else 0) else 0) := by
  have hw0 := wS_nonneg hV s'.1.2.2 c.2 (bPos s.1.2.1 c.1)
  have hm := medM_pos HS hV s
  have hm' := medM_pos HS hV s'
  have hRHS0 : 0 ≤ (if Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) = ∅
      then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 (bPos s.1.2.1 c.1) *
        (if O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) then 1 else 0) else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg (by positivity) hw0) zero_le_one
    · exact mul_nonneg (mul_nonneg (by positivity) hw0) (le_refl 0)
    · exact le_refl 0
  by_cases hz : O.kBrutoS Dd s c s' = 0
  · rw [hz, norm_zero, zero_mul, zero_div]; exact hRHS0
  have hnp : ¬ ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 := by
    intro h; apply hz; unfold kBrutoS; rw [if_pos h]
  have hS : c.2.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    apply hz
    unfold kBrutoS
    rw [if_neg hnp, kBruto_eq_transK H, if_pos ⟨hn, fun i hi => hnp ⟨i, hi⟩⟩]
  have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) := by
    rintro ⟨h, -⟩; rw [h] at hS; exact Finset.not_nonempty_empty hS
  have hkT : O.kBrutoS Dd s c s' = O.transK (Kbr O.Y) Dd s.1 c s'.1 := by
    unfold kBrutoS; rw [if_neg hnp, kBruto_eq_transK H, if_neg hlink]
  have hTne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by rw [← hkT]; exact hz
  have hcT : O.condT Dd s.1 c s'.1 := by
    by_contra hn; apply hTne; unfold transK; rw [if_neg hn]
  have hval : O.transK (Kbr O.Y) Dd s.1 c s'.1 = (O.pesoR Dd s.1 c s'.1 : ℂ) *
      Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) := by
    unfold transK; rw [if_pos hcT]
  have hKne : Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) ≠ 0 := by
    intro h0; apply hTne; rw [hval, h0, mul_zero]
  have hf : fase (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) = 0 := by
    by_contra hn; apply hKne; unfold Kbr; rw [if_neg (fun h => hn h.1)]
  have hKle : ‖Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ ≤ 1 := by
    unfold Kbr; split_ifs <;> simp
  have hcp := coluna_pesoR H HS hV hD s s' c hcT
  have hfilt : Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi; exact hnp ⟨i, hi⟩
  rw [hfilt, Finset.prod_empty, mul_one] at hcp
  obtain ⟨hc, _, _, hdv, hmem, _, _⟩ := hcT
  have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
  have hdet' : detN s'.1.1 s.1.1 = 2 * (((prodTup (dPos s'.1.2.1 c.1) *
      aProd (bPos s.1.2.1 c.1) : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ)) := by
    obtain ⟨m, hm⟩ := hdv
    have hd0' : ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hm, Int.mul_ediv_cancel_left _ hd0'] at hf
    unfold fase at hf
    rw [detN_anti, hm, prodTup_split s'.1.2.1 c.1, hc.1]
    push_cast
    linear_combination (-((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ)) * hf
  have hcond : O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) := by
    refine ⟨hS, (mem_SM s).2.2, hdet', ?_, bPos_fora_alvo (mem_SM s).1 hc⟩
    intro i hi
    rw [hmem]
    unfold memNova
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  rw [if_pos hfilt, if_pos hcond, mul_one, hkT, hval, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  calc |O.pesoR Dd s.1 c s'.1| * ‖Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
          (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ * O.medM s.1 / O.medM s'.1
      ≤ |O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1 := by
        apply div_le_div_of_nonneg_right _ hm'.le
        have := mul_le_mul_of_nonneg_left hKle (abs_nonneg (O.pesoR Dd s.1 c s'.1))
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hm.le
    _ ≤ _ := by unfold wS; exact hcp

/-! ## 3. A coluna da parte sem promoção: o ganho das posições -/

open Classical in
/-- **A coluna da parte crua sem promoção** (Lichtman (11.13), aresta invertida): o primo guardado
`b_{i*}` fixa a reta da fonte módulo `b_{i*}`; a média nas posições ganha `(nA+1)^{−k}` pelo teste 2
do alvo, e os `T_f` ruins custam `e^{−Λ/4}`. -/
theorem coluna_brutoS {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      2 ^ O.J.card * 16 *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have he0 := Real.exp_pos (-Λ / 4)
  have hRHS0 : 0 ≤ 2 ^ O.J.card * 16 *
      (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
    positivity
  by_cases hgood : O.bomL (s'.1.1, s'.1.2.1)
  swap
  · have h0 : ∀ s c, O.kBrutoS Dd s c s' = 0 := by
      intro s c
      have := norm_kBrutoS_le H s c s'
      have h2 : O.transK (Kbr O.Y) Dd s.1 c s'.1 = 0 := by
        unfold transK; rw [if_neg (fun h => hgood h.2.2.2.2.2.2)]
      rw [h2, norm_zero] at this
      exact norm_le_zero_iff.mp this
    simp only [h0, norm_zero, zero_mul, zero_div, Finset.sum_const_zero]
    exact hRHS0
  have ht' : s'.1.2.1 ∈ O.Tup (O.nA + 1) := (mem_SM s').1
  have hv'cop : Nat.Coprime s'.1.1.1 s'.1.1.2 := (mem_SM s').2.2
  have hcons' := consist_SM s'
  have hPB : s'.1.2.2.card ≤ B := by
    have := (mem_SM s').2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  set Q' := s'.1.2.2.image Prod.fst with hQ'
  have hQB : Q'.card ≤ B := Finset.card_image_le.trans hPB
  have hQ'mem : ∀ p, p ∈ Q' ↔ ∃ ℓ, (p, ℓ) ∈ s'.1.2.2 := by
    intro p
    rw [hQ', Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩
    · rintro ⟨ℓ, hℓ⟩; exact ⟨(p, ℓ), hℓ, rfl⟩
  have h2' : O.teste2 s'.1.2.1 (rV s'.1.1) := hgood.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcx := caixaV_limites hDYM
  have hv'box : s'.1.1 ∈ O.caixaV Dd := SM_caixa s'
  have hXv' : ⌈Dd * O.Y * O.M⌉₊ ≤ s'.1.1.1 := (hcx s'.1.1 hv'box).1
  -- passo 1: para cada escolha, pelas fontes
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b * 16 *
        (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) := by
    intro c
    refine (soma_fontes_abst s' c (fun s => ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1)
      ?_ ?_ (fun y => if y.2.2 = ∅ then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
        O.wS s'.1.2.2 c.2 y.2.1 * (if O.condBS s'.1 c y.1 y.2.1 then 1 else 0) else 0)
      ?_ ?_).trans ?_
    · intro s; have := medM_pos HS hV s; have := medM_pos HS hV s'; positivity
    · intro s h
      have hne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        have := norm_kBrutoS_le H s c s'
        rw [h0, norm_zero] at this
        rw [le_antisymm this (norm_nonneg _), zero_mul, zero_div]
      unfold transK at hne
      split_ifs at hne with hcT
      · have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by intro h0; apply hne; rw [h0]; simp
        exact ⟨hcT.1, hcT.2.2.2.2.1, lin_de_pesoR s.1 c s'.1 hpR⟩
      · exact absurd rfl hne
    · intro y
      by_cases h1 : y.2.2 = ∅
      · rw [if_pos h1]
        exact mul_nonneg (mul_nonneg (by positivity) (wS_nonneg hV _ _ _))
          (by split_ifs <;> norm_num)
      · rw [if_neg h1]
    · intro s
      exact pont_brutoS H HS hV hD s c s'
    · rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_le_sum (fun b _ => ?_)
      have hin : ∑ v ∈ O.caixaV Dd, (if O.condBS s'.1 c v b then (1 : ℝ) else 0) ≤
          16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) := by
        by_cases ha : O.admBS Dd s'.1 c.2 c.1 b
        · rw [if_pos ha, mul_one, Finset.sum_boole]
          have hsub : (O.caixaV Dd).filter (fun v => O.condBS s'.1 c v b) ⊆
              (O.caixaV Dd).filter (fun v => detN s'.1.1 v = 2 * (((prodTup (dPos s'.1.2.1 c.1) *
                aProd b : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ))) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hv.2.2.2.1⟩
          have hc16 := card_alvos_det hv'cop hX1 hXv' (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊ hcx
            (2 * (((prodTup (dPos s'.1.2.1 c.1) * aProd b : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ)))
          have := (Finset.card_le_card hsub).trans hc16
          exact_mod_cast this
        · rw [if_neg ha, mul_zero]
          apply le_of_eq
          refine Finset.sum_eq_zero (fun v hv => ?_)
          rw [if_neg (fun h => ha (by unfold admBS; exact ⟨v, hv, h⟩))]
      calc ∑ I ∈ (Finset.univ : Finset (Finset O.J)), ∑ v ∈ O.caixaV Dd,
            (if I = ∅ then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
              (if O.condBS s'.1 c v b then 1 else 0) else 0)
          = ∑ v ∈ O.caixaV Dd, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
              (if O.condBS s'.1 c v b then 1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
              ∑ v ∈ O.caixaV Dd, (if O.condBS s'.1 c v b then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
              (16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hin (mul_nonneg (by positivity) (wS_nonneg hV _ _ _))
        _ = _ := by ring
  -- passo 2: a soma nas escolhas
  have hstep2 : ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
        ∑ l : O.J → Fin (O.nA + 1), O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) := by
    calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1
        ≤ ∑ c : O.Escolha, ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
            O.wS s'.1.2.2 c.2 b * 16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) :=
          Finset.sum_le_sum (fun c _ => hcada c)
      _ = ∑ l : O.J → Fin (O.nA + 1), ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 S b * 16 *
            (if O.admBS Dd s'.1 S l b then 1 else 0) := Fintype.sum_prod_type _
      _ = ∑ S : Finset O.J, ∑ l : O.J → Fin (O.nA + 1), ∑ b ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 S b * 16 *
            (if O.admBS Dd s'.1 S l b then 1 else 0) := Finset.sum_comm
      _ = ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            16 / ((O.nA + 1 : ℝ) ^ O.J.card) *
              (O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun l _ => ?_))
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
  -- passo 3: o núcleo para cada conjunto guardado
  set K0 : ℝ := 2 * B + (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card * Real.exp (-Λ / 4)
    with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hstep3 : ∀ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
      O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) ≤ K0 := by
    intro S
    rcases S.eq_empty_or_nonempty with h0 | hSne
    · have hz : ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
          O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun l _ => ?_))
        rw [if_neg, mul_zero]
        rintro ⟨v, _, hc⟩
        have := hc.1
        rw [h0] at this
        exact Finset.not_nonempty_empty this
      rw [hz]; exact hK00
    · obtain ⟨I', hI'⟩ : ∃ I' : Finset ℕ, I' = S.map (Function.Embedding.subtype (· ∈ O.J)) :=
        ⟨_, rfl⟩
      have hIJ : I' ⊆ O.J := by
        intro j hj
        rw [hI'] at hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact i.2
      have hIne : I'.Nonempty := by rw [hI']; exact hSne.map
      have hmemI : ∀ i : O.J, i.1 ∈ I' ↔ i ∈ S := by
        intro i
        rw [hI', Finset.mem_map]
        constructor
        · rintro ⟨j, hj, hji⟩
          have : j = i := Subtype.ext hji
          rw [← this]; exact hj
        · intro hi; exact ⟨i, hi, rfl⟩
      have hadmS : ∀ l b, b ∈ Afam O.α O.x O.J → O.admBS Dd s'.1 S l b →
          (∀ i ∈ I', aExt b i ∈ Q') →
          Nat.Coprime (aProd b) (prodTup s'.1.2.1) ∧
          ∃ m : ℤ, (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
                (aExt b (I'.sup id)) - 16 / (aExt b (I'.sup id) : ℝ) ≤
              2 * ((prodTup (dPos s'.1.2.1 l) * O.Zv I' b * O.Tv I' b : ℕ) : ℝ) * rV s'.1.1 - m ∧
            2 * ((prodTup (dPos s'.1.2.1 l) * O.Zv I' b * O.Tv I' b : ℕ) : ℝ) * rV s'.1.1 - m ≤
              (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
                (aExt b (I'.sup id)) := by
        intro l b hb hadm _
        obtain ⟨v, hv, -, hcopv, hdet, hlines, hne⟩ := hadm
        refine ⟨cop_aProd_prodTup HS hb ht' hne, ?_⟩
        have hist := sup_mem_of_nonempty hIne
        have histJ := hIJ hist
        have hiS : (⟨I'.sup id, histJ⟩ : O.J) ∈ S := (hmemI ⟨I'.sup id, histJ⟩).mp hist
        have hq := hlines _ hiS
        rw [← aExt_val b ⟨I'.sup id, histJ⟩] at hq
        have hex : ∃ ℓ, (aExt b (I'.sup id), ℓ) ∈ s'.1.2.2 := ⟨_, hq⟩
        have hr := retaMem_mem hex
        have hl : linP (aExt b (I'.sup id)) v = retaMem s'.1.2.2 (aExt b (I'.sup id)) := by
          have := hcons'.2 _ hq _ hr rfl
          exact congrArg Prod.snd this
        obtain ⟨hb1, hb2, hx1⟩ := razao_caixa hDYM hv'box hv
        exact fase_de_adm HS hΛ hlam hx1 hv'cop hcopv hb1 hb2 ht' l hb hne hIJ hIne hdet hl
      have hnc := nucleo_cru HS hV ht' h2' Q' hIJ hIne
        (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
        (O.admBS Dd s'.1 S) hadmS
      have hle : ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
          O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) ≤
          ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            (if O.admBS Dd s'.1 S l b ∧ ∀ i ∈ I', aExt b i ∈ Q' then
              O.pesoTf I' (O.tfv I' b) else 0) := by
        refine Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun l _ => ?_))
        have hps := peso_S HS hV s'.1.2.2 S hIJ hmemI hQ'mem hb
        by_cases hadm : O.admBS Dd s'.1 S l b
        · rw [if_pos hadm, mul_one]
          by_cases hQ : ∀ i ∈ I', aExt b i ∈ Q'
          · rw [if_pos ⟨hadm, hQ⟩]
            rw [if_pos hQ] at hps
            exact hps
          · rw [if_neg (fun h => hQ h.2)]
            rw [if_neg hQ] at hps
            exact hps
        · rw [if_neg hadm, mul_zero]
          split_ifs
          · exact pesoTf_nonneg hV _ _
          · exact le_refl 0
      have hist := sup_mem_of_nonempty hIne
      have hQr : (Q'.card : ℝ) ≤ B := by exact_mod_cast hQB
      have hpow : ((Q'.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) ≤
          (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card := by
        push_cast
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (Q'.card : ℝ) ^ I'.card ≤ (1 + (B : ℝ)) ^ I'.card :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
          _ ≤ (1 + (B : ℝ)) ^ O.J.card :=
              pow_le_pow_right₀ (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
                (Finset.card_le_card hIJ)
      have hexp : Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ Real.exp (-Λ / 4) := by
        apply Real.exp_le_exp.mpr
        have := hlam _ (hIJ hist); linarith
      have hbound : 2 * (Q'.card : ℝ) + ((Q'.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) *
          Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ K0 := by
        rw [hK0]
        have h1 := mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        nlinarith
      exact hle.trans (hnc.trans hbound)
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoS Dd s c s'‖ * O.medM s.1 / O.medM s'.1
      ≤ 16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
        ∑ l : O.J → Fin (O.nA + 1), O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) :=
        hstep2
    _ ≤ 16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ _S : Finset O.J, K0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun S _ => hstep3 S)) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
          nsmul_eq_mul, hK0]
        push_cast
        field_simp

/-! ## 4. A norma da parte crua e a hipótese hK -/

open Classical in
/-- **A norma da parte crua das arestas ligadas** (Lichtman (11.13)): Schur com a linha com ganho e a
coluna crua na parte com promoção, e a linha crua e a coluna com ganho na parte sem promoção. -/
theorem norma_bruto {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.kBruto Dd s c s') u) ≤
      2 * ((2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
              (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
            (2 ^ O.J.card * 16 * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) +
          (2 ^ O.J.card * 16 * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
            (2 ^ O.J.card * 16 *
              (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)))) *
        norma2 (fun s => O.medM s.1) u := by
  have hm : ∀ s : O.SM Dd B, 0 < O.medM s.1 := fun s => medM_pos HS hV s
  have hKs : ∀ t a b, Kbr O.Y t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y := fun t a b h => Kbr_supp h
  have he0 := Real.exp_pos (-Λ / 4)
  have hprodV : 0 ≤ ∏ i ∈ O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i hi => by have := hV i hi; positivity)
  have hprodB : 0 ≤ ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hG0 : 0 ≤ 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) := by
    positivity
  have hI : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kBrutoI Dd s c s') u) ≤
      (2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
      (2 ^ O.J.card * 16 * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) *
      norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _
      (mul_nonneg (mul_nonneg (by positivity) hprodV) hG0) ?_ ?_ u
    · intro s
      simp only [mul_one]
      exact linha_brutoI H HS hV hD hDYM hΛ hlam s
    · intro s'
      simp only [mul_one]
      calc ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoI Dd s c s'‖ * O.medM s.1 / O.medM s'.1
          ≤ ∑ s : O.SM Dd B, ∑ c : O.Escolha,
              ‖O.transK (Kbr O.Y) Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 := by
            refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun c _ => ?_))
            apply div_le_div_of_nonneg_right _ (hm s').le
            exact mul_le_mul_of_nonneg_right (norm_kBrutoI_le H s c s') (hm s).le
        _ ≤ 2 ^ O.J.card * (16 * 1) * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) :=
            coluna_transK H HS hV hD hDYM (Kbr O.Y) hKs (fun a b => soma_Kbr_neg a b) s'
        _ = _ := by ring
  have hS : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kBrutoS Dd s c s') u) ≤
      (2 ^ O.J.card * 16 * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
      (2 ^ O.J.card * 16 *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
      norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _
      (mul_nonneg (by positivity) hprodB) ?_ ?_ u
    · intro s
      simp only [mul_one]
      calc ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoS Dd s c s'‖
          ≤ ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transK (Kbr O.Y) Dd s.1 c s'.1‖ :=
            Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ => norm_kBrutoS_le H s c s'))
        _ ≤ 2 ^ O.J.card * (16 * 1) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i) :=
            linha_transK H HS hV hD hDYM (Kbr O.Y) hKs (fun a b => soma_Kbr a b) s
        _ = _ := by ring
    · intro s'
      simp only [mul_one]
      exact coluna_brutoS H HS hV hD hDYM hΛ hlam s'
  have hsplit : ∀ s, opK (fun s c s' => O.kBruto Dd s c s') u s =
      ∑ j : Fin 2, ![opK (fun s c s' => O.kBrutoI Dd s c s') u s,
        opK (fun s c s' => O.kBrutoS Dd s c s') u s] j := by
    intro s
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    unfold opK
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only []
    rw [kBruto_IS]; ring
  unfold norma2
  simp_rw [hsplit]
  have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) (fun s => (hm s).le)
    (Finset.univ : Finset (Fin 2))
    (fun j s => ![opK (fun s c s' => O.kBrutoI Dd s c s') u s,
        opK (fun s c s' => O.kBrutoS Dd s c s') u s] j)
  refine hcs.trans ?_
  rw [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have h1 := hI u
  have h2 := hS u
  unfold norma2 at h1 h2
  push_cast
  nlinarith [h1, h2]

section defsRho
variable (O : DadosOp)

/-- O quadrado da norma da aresta limpa (`norma_limpa`). -/
noncomputable def rhoLimpa (N : ℕ) (Ξ : ℝ) : ℝ :=
  4 ^ O.J.card * ((1 / (O.V * O.Y)) ^ 2 * (21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2))

/-- O quadrado da norma da parte crua das ligadas (`norma_bruto`). -/
noncomputable def rhoBruto (B : ℕ) (Λ : ℝ) : ℝ :=
  2 * ((2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
          (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
        (2 ^ O.J.card * 16 * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) +
      (2 ^ O.J.card * 16 * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        (2 ^ O.J.card * 16 *
          (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))))

/-- O quadrado da norma da parte maior das ligadas (`norma_maior`). -/
noncomputable def rhoMaior (B : ℕ) (Pmin : ℝ) : ℝ :=
  2 * ((2 ^ O.J.card * (∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
          ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin))) *
        (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
          (16 * O.L ^ (3 * O.A₀) / O.Y))) *
          ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i))) +
      (2 ^ O.J.card * (16 * (((Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉).card : ℝ) *
          (16 * O.L ^ (3 * O.A₀) / O.Y))) * ∏ i : O.J, (1 + (B : ℝ) / O.Vi i)) *
        (2 ^ O.J.card * ((1 + (B : ℝ)) ^ O.J.card * ∏ i : O.J, (1 + 1 / O.Vi i)) *
          ((16 * O.L ^ (3 * O.A₀) / O.Y) * (O.J.card * CntR O.Y Pmin))))

end defsRho

/-- **A hipótese hK de `momento_medio_le`, explícita** (Lichtman (11.11)–(11.15)): a norma assinada da
aresta média em L²(m) tem quadrado ≤ 3(ρ_limpa + ρ_crua + ρ_maior). -/
theorem hK_explicita {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 1 ≤ Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u) ≤
      3 * (O.rhoLimpa N Ξ + O.rhoBruto B Λ + O.rhoMaior B Pmin) *
        norma2 (fun s => O.medM s.1) u := by
  have hDYM0 : 0 < Dd * O.Y * O.M := by linarith
  exact hK_de_partes H HS hV
    (fun u => norma_limpa H HS hV hD hDYM hY1 hN hΞ hδ u)
    (fun u => norma_bruto H HS hV hD hDYM0 hΛ hlam u)
    (fun u => norma_maior H HS hV hD hDYM0 hY1 hP0 hPmin u) u

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.peso_S
#print axioms H1Lichtman.DadosOp.pont_brutoS
#print axioms H1Lichtman.DadosOp.coluna_brutoS
#print axioms H1Lichtman.DadosOp.norma_bruto
#print axioms H1Lichtman.DadosOp.hK_explicita
