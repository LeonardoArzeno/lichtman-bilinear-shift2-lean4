/-
# A linha da parte crua das arestas ligadas com promoção   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Lichtman (11.13): a parte crua das arestas ligadas em que
  algum primo volta da memória tem linha pequena: a média nas posições l dá o fator (nA+1)^{−k} (no
  máximo dois valores de U = d_l·Z·T_f por primo que volta, `nucleo_cru`), e os T_f ruins pesam e^{−λ/4}.

DEFINIÇÕES
  Kbr Y t a b = [fase(t; a, b) = 0 e |t| < 9Y] (o núcleo cru com o corte que o suporte de η já impõe).
  retaMem P p = a reta guardada de p em P.
  kBrutoI / kBrutoS = kBruto nas transições com / sem primo que volta.
  condBI σ l v' a = v' primitivo, det(v, v') = 2(d_l·∏a − ∏t), retas guardadas iguais às de v', algum
  primo de a guardado, a fora da tupla;  admBI = algum v' da caixa cumpre condBI.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `kBruto_eq_transK` : kBruto = transK Kbr fora das transições limpas (usa o suporte de η).
  * `soma_Kbr`, `soma_Kbr_neg` : Σ_t |Kbr(t; a, b)| ≤ 1.
  * `razao_caixa` : x'/x ∈ [1/16, 16] na caixa.
  * `fase_de_adm` : uma transição admissível põe 2Uρ_v em [θ₀ − 16/p, θ₀] módulo 1 (de `fase_alvo`).
  * `peso_pend` : ∏_i fcB(a_i)/V_i ≤ ∏_{i pendente} 1/V_i · peso(T_f).
  * `pont_brutoI` : |kBrutoI| ≤ (nA+1)^{−k}·∏_i fcB(a_i)/V_i·[condBI].
  * `linha_brutoI` : Σ_{s', c} |kBrutoI(s, c, s')| ≤ 2^k·16·∏_{i∈J}(1 + 1/V_i)·(2B/(nA+1)^k + (1+B)^k e^{−Λ/4}).

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0, DYM > 0, e Λ com 1 ≤ Λ ≤ λ_i para todo i ∈ J.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1), (6.1), (9.16); Λ = λ_1 = (log x)^α, que é ≥ 1 quando log x ≥ 1 e α > 0.
-/
import H13CruaNucleo
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-- O núcleo cru com o corte `|t| < 9Y` (automático no suporte de `η`). -/
noncomputable def Kbr (Y : ℝ) (t a b : ℤ) : ℂ :=
  if fase t a b = 0 ∧ |(t : ℝ)| < 9 * Y then 1 else 0

theorem Kbr_supp {Y : ℝ} {t a b : ℤ} (h : Kbr Y t a b ≠ 0) : |(t : ℝ)| < 9 * Y := by
  unfold Kbr at h
  by_contra hc
  apply h
  rw [if_neg (fun h' => hc h'.2)]

theorem soma_Kbr {Y : ℝ} (a b : ℤ) :
    ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Kbr Y k a b‖ ≤ 1 := by
  calc ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Kbr Y k a b‖
      ≤ ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, (if k = 2 * a - 2 * b then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        unfold Kbr
        by_cases h1 : fase k a b = 0 ∧ |(k : ℝ)| < 9 * Y
        · have hk : k = 2 * a - 2 * b := by have := h1.1; unfold fase at this; omega
          rw [if_pos h1, if_pos hk]; simp
        · rw [if_neg h1, norm_zero]; split_ifs <;> norm_num
    _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

theorem soma_Kbr_neg {Y : ℝ} (a b : ℤ) :
    ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Kbr Y (-k) a b‖ ≤ 1 := by
  calc ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, ‖Kbr Y (-k) a b‖
      ≤ ∑ k ∈ Finset.Icc (-⌈9 * Y⌉) ⌈9 * Y⌉, (if k = 2 * b - 2 * a then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        unfold Kbr
        by_cases h1 : fase (-k) a b = 0 ∧ |((-k : ℤ) : ℝ)| < 9 * Y
        · have hk : k = 2 * b - 2 * a := by have := h1.1; unfold fase at this; omega
          rw [if_pos h1, if_pos hk]; simp
        · rw [if_neg h1, norm_zero]; split_ifs <;> norm_num
    _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

open Classical in
/-- A reta guardada do primo `p` na memória `P` (0 se não há). -/
noncomputable def retaMem (P : Finset (ℕ × ℕ)) (p : ℕ) : ℕ :=
  if h : ∃ ℓ, (p, ℓ) ∈ P then Classical.choose h else 0

theorem retaMem_mem {P : Finset (ℕ × ℕ)} {p : ℕ} (h : ∃ ℓ, (p, ℓ) ∈ P) : (p, retaMem P p) ∈ P := by
  classical
  unfold retaMem
  rw [dif_pos h]
  exact Classical.choose_spec h

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. O núcleo cru como `transK` e as duas partes -/

open Classical in
theorem kBruto_eq_transK {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kBruto Dd s c s' = if (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) then 0
      else O.transK (Kbr O.Y) Dd s.1 c s'.1 := by
  classical
  unfold kBruto transK
  by_cases h1 : c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : O.condT Dd s.1 c s'.1
    · rw [if_pos h2, if_pos h2]
      by_cases hA : O.η ((aProd (bPos s'.1.2.1 c.1) : ℝ) / O.Y) = 0
      · have : O.pesoR Dd s.1 c s'.1 = 0 := by
          unfold pesoR pesoT; rw [hA]; ring
        rw [this]; push_cast; ring
      · by_cases hB : O.η ((aProd (bPos s.1.2.1 c.1) : ℝ) / O.Y) = 0
        · have : O.pesoR Dd s.1 c s'.1 = 0 := by
            unfold pesoR pesoT; rw [hB]; ring
          rw [this]; push_cast; ring
        · obtain ⟨hA1, hA2⟩ := H.hηs _ hA
          obtain ⟨hB1, hB2⟩ := H.hηs _ hB
          have hY := H.hY
          have hA1' : O.Y ≤ (aProd (bPos s'.1.2.1 c.1) : ℝ) := by
            rwa [le_div_iff₀ hY, one_mul] at hA1
          have hA2' : (aProd (bPos s'.1.2.1 c.1) : ℝ) ≤ 4 * O.Y := by
            rwa [div_le_iff₀ hY] at hA2
          have hB1' : O.Y ≤ (aProd (bPos s.1.2.1 c.1) : ℝ) := by
            rwa [le_div_iff₀ hY, one_mul] at hB1
          have hB2' : (aProd (bPos s.1.2.1 c.1) : ℝ) ≤ 4 * O.Y := by
            rwa [div_le_iff₀ hY] at hB2
          unfold Kbr
          congr 1
          by_cases hf : fase (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
              (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) = 0
          · have hTe : detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ) =
                2 * (aProd (bPos s'.1.2.1 c.1) : ℤ) - 2 * (aProd (bPos s.1.2.1 c.1) : ℤ) := by
              unfold fase at hf; linarith
            have hlt : |((detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ) : ℤ) : ℝ)| <
                9 * O.Y := by
              rw [hTe]; push_cast
              rw [abs_lt]; constructor <;> linarith
            rw [if_pos hf, if_pos ⟨hf, hlt⟩]
          · rw [if_neg hf, if_neg (fun h => hf h.1)]
    · rw [if_neg h2, if_neg h2]

open Classical in
/-- A parte crua com promoção (`I ≠ ∅`). -/
noncomputable def kBrutoI (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then O.kBruto Dd s c s' else 0

open Classical in
/-- A parte crua sem promoção (`I = ∅`, logo `S ≠ ∅`). -/
noncomputable def kBrutoS (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then 0 else O.kBruto Dd s c s'

theorem kBruto_IS {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kBruto Dd s c s' = O.kBrutoI Dd s c s' + O.kBrutoS Dd s c s' := by
  unfold kBrutoI kBrutoS
  split_ifs <;> ring

theorem norm_kBrutoI_le {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoI Dd s c s'‖ ≤ ‖O.transK (Kbr O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kBrutoI
  rw [kBruto_eq_transK H]
  split_ifs <;> simp

theorem norm_kBrutoS_le {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoS Dd s c s'‖ ≤ ‖O.transK (Kbr O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kBrutoS
  rw [kBruto_eq_transK H]
  split_ifs <;> simp

/-! ## 2. Ferramentas: razão na caixa, fase de uma transição admissível, peso dos pendentes -/

theorem razao_caixa {Dd : ℝ} (hDYM : 0 < Dd * O.Y * O.M) {v v' : ℕ × ℕ} (hv : v ∈ O.caixaV Dd)
    (hv' : v' ∈ O.caixaV Dd) :
    (1 / 16 : ℝ) ≤ (v'.1 : ℝ) / v.1 ∧ (v'.1 : ℝ) / v.1 ≤ 16 ∧ 1 ≤ v.1 := by
  have hcx := caixaV_limites hDYM
  obtain ⟨h1, h2⟩ := hcx v hv
  obtain ⟨h1', h2'⟩ := hcx v' hv'
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hv1 : 1 ≤ v.1 := le_trans hX1 h1
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hv1
  refine ⟨?_, ?_, hv1⟩
  · rw [le_div_iff₀ hx0]
    have h3 : v.1 ≤ 16 * v'.1 := by omega
    have : (v.1 : ℝ) ≤ 16 * v'.1 := by exact_mod_cast h3
    linarith
  · rw [div_le_iff₀ hx0]
    have h3 : v'.1 ≤ 16 * v.1 := by omega
    have : (v'.1 : ℝ) ≤ 16 * v.1 := by exact_mod_cast h3
    linarith

/-- **A fase de uma transição admissível** (de `fase_alvo`): para `a` fora da tupla, com
`det(v, v') = 2(d_l·∏a − ∏t)` e `v'` na reta `ℓ` do primo `p = a_{i*}`, `2Uρ_v` está em
`[θ₀ − 16/p, θ₀]` módulo 1, com `U = d_l·Z·T_f`. -/
theorem fase_de_adm (HS : O.HipSup) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    {v v' : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) (hcop' : Nat.Coprime v'.1 v'.2)
    (hbox1 : (1 / 16 : ℝ) ≤ (v'.1 : ℝ) / v.1) (hbox2 : (v'.1 : ℝ) / v.1 ≤ 16)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) (l : O.J → Fin (O.nA + 1))
    {a : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J) (hne : ∀ i j, a i ≠ t i j)
    {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) {ℓ : ℕ}
    (hdet : detN v v' = 2 * (((prodTup (dPos t l) * aProd a : ℕ) : ℤ) - (prodTup t : ℤ)))
    (hlin : linP (aExt a (I.sup id)) v' = ℓ) :
    ∃ m : ℤ, theta0 v (aExt a (I.sup id)) ℓ (prodTup t : ℤ) - 16 / (aExt a (I.sup id) : ℝ) ≤
        2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * rV v - m ∧
      2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * rV v - m ≤
        theta0 v (aExt a (I.sup id)) ℓ (prodTup t : ℤ) := by
  have hist := sup_mem_of_nonempty hI
  have histJ : I.sup id ∈ O.J := hIJ hist
  have hpa : aExt a (I.sup id) = a ⟨I.sup id, histJ⟩ := aExt_val a ⟨I.sup id, histJ⟩
  have hpP : aExt a (I.sup id) ∈ Pint O.α O.x (I.sup id) := by
    rw [hpa]; exact mem_Afam.mp ha ⟨I.sup id, histJ⟩
  obtain ⟨hpp, hpl, -⟩ := mem_Pint.mp hpP
  have hp3 : 3 ≤ aExt a (I.sup id) := by
    have h1 : Λ ≤ lam O.α O.x (I.sup id) := hlam _ histJ
    have h2 : Real.exp 1 ≤ Real.exp (lam O.α O.x (I.sup id)) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h4 : (2 : ℝ) < (aExt a (I.sup id) : ℝ) := by linarith
    have h5 : 2 < aExt a (I.sup id) := by exact_mod_cast h4
    omega
  have hcopA := cop_aProd_prodTup HS ha ht hne
  have hpA : aExt a (I.sup id) ∣ aProd a := by
    rw [hpa]; exact Finset.dvd_prod_of_mem a (Finset.mem_univ _)
  have hdec := aProd_decomp hIJ hI a
  have hD : ((prodTup (dPos t l) * aProd a : ℕ) : ℤ) =
      ((aExt a (I.sup id) : ℕ) : ℤ) * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℤ) := by
    rw [hdec]; push_cast; ring
  have hpc : ¬ ((aExt a (I.sup id) : ℕ) : ℤ) ∣ 2 * (prodTup t : ℤ) := by
    intro h
    have h' : aExt a (I.sup id) ∣ 2 * prodTup t := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul hpp).mp h' with h2 | h2
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · have hc : Nat.Coprime (aExt a (I.sup id)) (prodTup t) := Nat.Coprime.coprime_dvd_left hpA hcopA
      have := Nat.Coprime.eq_one_of_dvd hc h2
      omega
  obtain ⟨m, h1, h2⟩ := fase_alvo (c₀ := (prodTup t : ℤ))
    (D := ((prodTup (dPos t l) * aProd a : ℕ) : ℤ)) hx hcop hpp
    (by rw [hD]; exact Dvd.intro _ rfl) hpc hdet
    (linP_cong hpp (nao_dvd_ambos hpp hcop') hlin) hbox1 hbox2
  have hq : ((prodTup (dPos t l) * aProd a : ℕ) : ℤ) / ((aExt a (I.sup id) : ℕ) : ℤ) =
      ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℤ) := by
    rw [hD]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hpp.ne_zero)
  rw [hq, Int.cast_natCast] at h1 h2
  exact ⟨m, h1, h2⟩

open Classical in
/-- **O peso dos primos que chegam** separado em pendentes (`1/V_i`) e que nascem (`w_i`). -/
theorem peso_pend (hV : ∀ i ∈ O.J, 0 < O.Vi i) (P : Finset (ℕ × ℕ)) {a : O.J → ℕ}
    (ha : a ∈ Afam O.α O.x O.J) :
    ∏ i : O.J, fcB P (a i) / O.Vi i ≤
      (∏ i ∈ O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ P), 1 / O.Vi i) *
        O.pesoTf (O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ P))
          (O.tfv (O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ P)) a) := by
  set I' := O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ P) with hI'
  have hIJ : I' ⊆ O.J := Finset.filter_subset _ _
  have e1 : ∏ i : O.J, fcB P (a i) / O.Vi i = ∏ j ∈ O.J, fcB P (aExt a j) / O.Vi j := by
    rw [← Finset.prod_coe_sort O.J (fun j => fcB P (aExt a j) / O.Vi j)]
    exact Finset.prod_congr rfl (fun j _ => by rw [aExt_val])
  have e2 : O.pesoTf I' (O.tfv I' a) = ∏ j ∈ O.J \ I', O.wP j (aExt a j) := by
    unfold pesoTf tfv
    exact Finset.prod_coe_sort (O.J \ I') (fun j => O.wP j (aExt a j))
  rw [e1, e2, ← Finset.prod_sdiff hIJ, mul_comm (∏ i ∈ I', 1 / O.Vi i)]
  have hpos : ∀ j ∈ O.J, 0 < aExt a j := by
    intro j hj
    rw [show aExt a j = a ⟨j, hj⟩ from aExt_val a ⟨j, hj⟩]
    exact (prime_of_mem_Pint (mem_Afam.mp ha ⟨j, hj⟩)).pos
  have h1 : ∏ j ∈ O.J \ I', fcB P (aExt a j) / O.Vi j ≤ ∏ j ∈ O.J \ I', O.wP j (aExt a j) := by
    apply Finset.prod_le_prod₀
    · intro j hj
      have := hV j (Finset.mem_sdiff.mp hj).1
      exact div_nonneg (fcB_nonneg _ _) this.le
    · intro j hj
      obtain ⟨hjJ, hjI⟩ := Finset.mem_sdiff.mp hj
      have hnp : ¬ ∃ ℓ, (aExt a j, ℓ) ∈ P := by
        intro h; apply hjI; rw [hI', Finset.mem_filter]; exact ⟨hjJ, h⟩
      have hVj := hV j hjJ
      have hpj : (0 : ℝ) < aExt a j := by exact_mod_cast hpos j hjJ
      unfold fcB wP
      rw [if_neg hnp]
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  have h2 : ∏ j ∈ I', fcB P (aExt a j) / O.Vi j = ∏ j ∈ I', 1 / O.Vi j := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ∈ O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ P) := by rw [hI'] at hj; exact hj
    have hp : ∃ ℓ, (aExt a j, ℓ) ∈ P := (Finset.mem_filter.mp hj').2
    unfold fcB
    rw [if_pos hp]
  rw [h2]
  apply mul_le_mul_of_nonneg_right h1
  exact Finset.prod_nonneg (fun j hj => by have := hV j (hIJ hj); positivity)

/-! ## 3. A linha da parte com promoção: o ganho das posições -/

section defsI
variable (O : DadosOp)

/-- A condição de um alvo `(v', a)` da parte crua com promoção, na posição `l`. -/
def condBI (σ : O.EstM) (l : O.J → Fin (O.nA + 1)) (v' : ℕ × ℕ) (a : O.J → ℕ) : Prop :=
  Nat.Coprime v'.1 v'.2 ∧
    detN σ.1 v' = 2 * (((prodTup (dPos σ.2.1 l) * aProd a : ℕ) : ℤ) - (prodTup σ.2.1 : ℤ)) ∧
    (∀ i : O.J, ∀ ℓ, (a i, ℓ) ∈ σ.2.2 → ℓ = linP (a i) v') ∧
    (∃ i : O.J, ∃ ℓ, (a i, ℓ) ∈ σ.2.2) ∧ (∀ i j, a i ≠ σ.2.1 i j)

/-- A admissibilidade de `(l, a)`: algum alvo `v'` da caixa cumpre `condBI`. -/
def admBI (Dd : ℝ) (σ : O.EstM) (l : O.J → Fin (O.nA + 1)) (a : O.J → ℕ) : Prop :=
  ∃ v' ∈ O.caixaV Dd, O.condBI σ l v' a

end defsI

open Classical in
/-- A cota pontual da parte crua com promoção. -/
theorem pont_brutoI {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoI Dd s c s'‖ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
      (∏ i : O.J, fcB s.1.2.2 (bPos s'.1.2.1 c.1 i) / O.Vi i) *
      (if O.condBI s.1 c.1 s'.1.1 (bPos s'.1.2.1 c.1) then 1 else 0) := by
  have hA0 : 0 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
      ∏ i : O.J, fcB s.1.2.2 (bPos s'.1.2.1 c.1 i) / O.Vi i :=
    mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le))
  by_cases hz : O.kBrutoI Dd s c s' = 0
  · rw [hz, norm_zero]; exact mul_nonneg hA0 (by split_ifs <;> norm_num)
  have hpend : ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 := by
    by_contra hn; apply hz; unfold kBrutoI; rw [if_neg hn]
  have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) := by
    rintro ⟨-, h⟩; obtain ⟨i, hi⟩ := hpend; exact h i hi
  have hkT : O.kBrutoI Dd s c s' = O.transK (Kbr O.Y) Dd s.1 c s'.1 := by
    unfold kBrutoI; rw [if_pos hpend, kBruto_eq_transK H, if_neg hlink]
  have hTne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by rw [← hkT]; exact hz
  have hcT : O.condT Dd s.1 c s'.1 := by
    by_contra hn; apply hTne; unfold transK; rw [if_neg hn]
  have hval : O.transK (Kbr O.Y) Dd s.1 c s'.1 = (O.pesoR Dd s.1 c s'.1 : ℂ) *
      Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) := by
    unfold transK; rw [if_pos hcT]
  have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by
    intro h0; apply hTne; rw [hval, h0]; simp
  have hKne : Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) ≠ 0 := by
    intro h0; apply hTne; rw [hval, h0, mul_zero]
  have hf : fase (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) = 0 := by
    by_contra hn; apply hKne; unfold Kbr; rw [if_neg (fun h => hn h.1)]
  have hKle : ‖Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ ≤ 1 := by
    unfold Kbr; split_ifs <;> simp
  obtain ⟨hc, hD1, _, hdv, _, _, _⟩ := hcT
  have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
  have hdet : detN s.1.1 s'.1.1 = 2 * (((prodTup (dPos s.1.2.1 c.1) *
      aProd (bPos s'.1.2.1 c.1) : ℕ) : ℤ) - (prodTup s.1.2.1 : ℤ)) := by
    obtain ⟨m, hm⟩ := hdv
    have hd0' : ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hm, Int.mul_ediv_cancel_left _ hd0'] at hf
    unfold fase at hf
    rw [hm, prodTup_split s.1.2.1 c.1]
    push_cast
    linear_combination ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) * hf
  have hcond : O.condBI s.1 c.1 s'.1.1 (bPos s'.1.2.1 c.1) :=
    ⟨(mem_SM s').2.2, hdet, lin_de_pesoR s.1 c s'.1 hpR, hpend, hc.2⟩
  rw [if_pos hcond, mul_one, hkT, hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_pesoR_le H hV hD s.1 c s'.1 hD1
  exact le_trans (mul_le_mul_of_nonneg_left hKle (abs_nonneg _)) (by rw [mul_one]; exact h1)

open Classical in
/-- **A linha da parte crua com promoção** (Lichtman (11.13)): a média nas posições ganha
`(nA+1)^{−k}` pelo teste 2 (`nucleo_cru`); os `T_f` ruins custam `e^{−Λ/4}`. -/
theorem linha_brutoI {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (s : O.SM Dd B) :
    ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoI Dd s c s'‖ ≤
      2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have hprodV : 0 ≤ ∏ i ∈ O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i hi => by have := hV i hi; positivity)
  have he0 := Real.exp_pos (-Λ / 4)
  have hRHS0 : 0 ≤ 2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
      (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
    positivity
  by_cases hgood : O.bomL (s.1.1, s.1.2.1)
  swap
  · have h0 : ∀ s' c, O.kBrutoI Dd s c s' = 0 := by
      intro s' c
      have := norm_kBrutoI_le H s c s'
      have h2 : O.transK (Kbr O.Y) Dd s.1 c s'.1 = 0 := by
        unfold transK; rw [if_neg (fun h => hgood h.2.2.2.2.2.1)]
      rw [h2, norm_zero] at this
      exact norm_le_zero_iff.mp this
    simp only [h0, norm_zero, Finset.sum_const_zero]
    exact hRHS0
  have ht : s.1.2.1 ∈ O.Tup (O.nA + 1) := (mem_SM s).1
  have hvcop : Nat.Coprime s.1.1.1 s.1.1.2 := (mem_SM s).2.2
  have hPB : s.1.2.2.card ≤ B := by
    have := (mem_SM s).2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  set Q := s.1.2.2.image Prod.fst with hQ
  have hQB : Q.card ≤ B := Finset.card_image_le.trans hPB
  have h2 : O.teste2 s.1.2.1 (rV s.1.1) := hgood.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcx := caixaV_limites hDYM
  have hvbox : s.1.1 ∈ O.caixaV Dd := SM_caixa s
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s.1.1.1 := (hcx s.1.1 hvbox).1
  set w : (O.J → ℕ) → ℝ := fun a => ∏ i : O.J, fcB s.1.2.2 (a i) / O.Vi i with hw
  have hw0 : ∀ a, 0 ≤ w a := fun a =>
    Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)
  -- passo 1: para cada escolha, pelos alvos
  have hcada : ∀ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kBrutoI Dd s c s'‖ ≤
      ∑ a ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a * 16 *
        (if O.admBI Dd s.1 c.1 a then 1 else 0) := by
    intro c
    refine (soma_alvos_abst s c (fun s' => ‖O.kBrutoI Dd s c s'‖) (fun _ => norm_nonneg _) ?_
      (fun y => 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w y.2 *
        (if O.condBI s.1 c.1 y.1 y.2 then 1 else 0)) ?_ ?_).trans ?_
    · intro s' h
      have hne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        have := norm_kBrutoI_le H s c s'
        rw [h0, norm_zero] at this
        exact le_antisymm this (norm_nonneg _)
      unfold transK at hne
      split_ifs at hne with hcT
      · exact ⟨hcT.1, hcT.2.2.2.2.1⟩
      · exact absurd rfl hne
    · intro y
      exact mul_nonneg (mul_nonneg (by positivity) (hw0 _)) (by split_ifs <;> norm_num)
    · intro s'
      exact pont_brutoI H hV hD s c s'
    · rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hin : ∑ v' ∈ O.caixaV Dd, (if O.condBI s.1 c.1 v' a then (1 : ℝ) else 0) ≤
          16 * (if O.admBI Dd s.1 c.1 a then 1 else 0) := by
        by_cases ha : O.admBI Dd s.1 c.1 a
        · rw [if_pos ha, mul_one, Finset.sum_boole]
          have hsub : (O.caixaV Dd).filter (fun v' => O.condBI s.1 c.1 v' a) ⊆
              (O.caixaV Dd).filter (fun v' => detN s.1.1 v' = 2 * (((prodTup (dPos s.1.2.1 c.1) *
                aProd a : ℕ) : ℤ) - (prodTup s.1.2.1 : ℤ))) := by
            intro v' hv'
            rw [Finset.mem_filter] at hv' ⊢
            exact ⟨hv'.1, hv'.2.2.1⟩
          have hc16 := card_alvos_det hvcop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊ hcx
            (2 * (((prodTup (dPos s.1.2.1 c.1) * aProd a : ℕ) : ℤ) - (prodTup s.1.2.1 : ℤ)))
          have := (Finset.card_le_card hsub).trans hc16
          exact_mod_cast this
        · rw [if_neg ha, mul_zero]
          apply le_of_eq
          refine Finset.sum_eq_zero (fun v' hv' => ?_)
          rw [if_neg (fun h => ha (by unfold admBI; exact ⟨v', hv', h⟩))]
      calc ∑ v' ∈ O.caixaV Dd, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a *
            (if O.condBI s.1 c.1 v' a then 1 else 0)
          = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a *
            ∑ v' ∈ O.caixaV Dd, (if O.condBI s.1 c.1 v' a then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a * (16 * (if O.admBI Dd s.1 c.1 a then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hin (mul_nonneg (by positivity) (hw0 a))
        _ = _ := by ring
  -- passo 2: a soma nas escolhas (a média nas posições fica dentro)
  have hstep2 : ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kBrutoI Dd s c s'‖ ≤
      2 ^ O.J.card * (16 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
        ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) := by
    calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kBrutoI Dd s c s'‖
        ≤ ∑ c : O.Escolha, ∑ a ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a * 16 *
            (if O.admBI Dd s.1 c.1 a then 1 else 0) := Finset.sum_le_sum (fun c _ => hcada c)
      _ = ∑ l : O.J → Fin (O.nA + 1), ∑ S : Finset O.J, ∑ a ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * w a * 16 * (if O.admBI Dd s.1 l a then 1 else 0) :=
          Fintype.sum_prod_type _
      _ = ∑ l : O.J → Fin (O.nA + 1), ∑ a ∈ Afam O.α O.x O.J,
            2 ^ O.J.card * (16 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (w a * (if O.admBI Dd s.1 l a then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
            nsmul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          push_cast
          ring
      _ = ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            2 ^ O.J.card * (16 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (w a * (if O.admBI Dd s.1 l a then 1 else 0)) :=
          Finset.sum_comm
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
  -- a hipótese de fase do núcleo
  have hadmI : ∀ I' : Finset ℕ, I' ⊆ O.J → I'.Nonempty →
      ∀ l a, a ∈ Afam O.α O.x O.J → O.admBI Dd s.1 l a → (∀ i ∈ I', aExt a i ∈ Q) →
      Nat.Coprime (aProd a) (prodTup s.1.2.1) ∧
      ∃ m : ℤ, (fun p => theta0 s.1.1 p (retaMem s.1.2.2 p) (prodTup s.1.2.1 : ℤ))
            (aExt a (I'.sup id)) - 16 / (aExt a (I'.sup id) : ℝ) ≤
          2 * ((prodTup (dPos s.1.2.1 l) * O.Zv I' a * O.Tv I' a : ℕ) : ℝ) * rV s.1.1 - m ∧
        2 * ((prodTup (dPos s.1.2.1 l) * O.Zv I' a * O.Tv I' a : ℕ) : ℝ) * rV s.1.1 - m ≤
          (fun p => theta0 s.1.1 p (retaMem s.1.2.2 p) (prodTup s.1.2.1 : ℤ))
            (aExt a (I'.sup id)) := by
    intro I' hIJ hI l a ha hadm hQa
    obtain ⟨v', hv', hcop', hdet, hlin, -, hne⟩ := hadm
    refine ⟨cop_aProd_prodTup HS ha ht hne, ?_⟩
    have hist := sup_mem_of_nonempty hI
    have histJ := hIJ hist
    obtain ⟨q, hqP, hq1⟩ := Finset.mem_image.mp (hQa _ hist)
    have hex : ∃ ℓ, (aExt a (I'.sup id), ℓ) ∈ s.1.2.2 := ⟨q.2, by rw [← hq1]; exact hqP⟩
    have hmemP := retaMem_mem hex
    have hl := hlin ⟨I'.sup id, histJ⟩ (retaMem s.1.2.2 (aExt a (I'.sup id)))
      (by rw [← aExt_val a ⟨I'.sup id, histJ⟩]; exact hmemP)
    rw [← aExt_val a ⟨I'.sup id, histJ⟩] at hl
    obtain ⟨hb1, hb2, hx1⟩ := razao_caixa hDYM hvbox hv'
    exact fase_de_adm HS hΛ hlam hx1 hvcop hcop' hb1 hb2 ht l ha hne hIJ hI hdet hl.symm
  -- passo 3: separar pelo conjunto dos pendentes e aplicar o núcleo
  set K0 : ℝ := 2 * B + (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card * Real.exp (-Λ / 4)
    with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hmaps : ∀ a ∈ Afam O.α O.x O.J,
      O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) ∈ O.J.powerset := fun a _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hfw : ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) =
      ∑ I' ∈ O.J.powerset, ∑ a ∈ (Afam O.α O.x O.J).filter
        (fun a => O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) = I'),
        ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) :=
    (Finset.sum_fiberwise_of_maps_to
      (g := fun a => O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2)) hmaps _).symm
  have hstep3 : ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
      w a * (if O.admBI Dd s.1 l a then 1 else 0) ≤ (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * K0 := by
    rw [hfw]
    have hpo : ∑ I' ∈ O.J.powerset, ∏ i ∈ I', 1 / O.Vi i = ∏ i ∈ O.J, (1 + 1 / O.Vi i) := by
      rw [Finset.prod_one_add]
    rw [← hpo, Finset.sum_mul]
    refine Finset.sum_le_sum (fun I' hI' => ?_)
    have hIJ : I' ⊆ O.J := Finset.mem_powerset.mp hI'
    have hPV : 0 ≤ ∏ i ∈ I', 1 / O.Vi i :=
      Finset.prod_nonneg (fun i hi => by have := hV i (hIJ hi); positivity)
    rcases I'.eq_empty_or_nonempty with h0 | hne
    · have hz : ∑ a ∈ (Afam O.α O.x O.J).filter
          (fun a => O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) = I'),
          ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun l _ => ?_))
        have hpa := (Finset.mem_filter.mp ha).2
        rw [if_neg, mul_zero]
        rintro ⟨v', _, hc⟩
        obtain ⟨i, ℓ, hiℓ⟩ := hc.2.2.2.1
        have hmem : i.1 ∈ O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) := by
          rw [Finset.mem_filter]
          exact ⟨i.2, ℓ, by rw [aExt_val]; exact hiℓ⟩
        rw [hpa, h0] at hmem
        exact Finset.notMem_empty _ hmem
      rw [hz]
      exact mul_nonneg hPV hK00
    · have hfib : ∑ a ∈ (Afam O.α O.x O.J).filter
          (fun a => O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) = I'),
          ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) ≤
          (∏ i ∈ I', 1 / O.Vi i) * ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            (if O.admBI Dd s.1 l a ∧ ∀ i ∈ I', aExt a i ∈ Q then O.pesoTf I' (O.tfv I' a) else 0) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum (fun a ha => ?_)
        rw [Finset.mul_sum]
        by_cases hpa : O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) = I'
        · rw [if_pos hpa]
          refine Finset.sum_le_sum (fun l _ => ?_)
          by_cases hadm : O.admBI Dd s.1 l a
          · have hQa : ∀ i ∈ I', aExt a i ∈ Q := by
              intro i hi
              rw [← hpa] at hi
              obtain ⟨ℓ, hℓ⟩ := (Finset.mem_filter.mp hi).2
              exact Finset.mem_image.mpr ⟨(aExt a i, ℓ), hℓ, rfl⟩
            rw [if_pos hadm, if_pos ⟨hadm, hQa⟩, mul_one]
            have hpp := peso_pend hV s.1.2.2 ha
            rw [hpa] at hpp
            exact hpp
          · rw [if_neg hadm, mul_zero]
            apply mul_nonneg hPV
            split_ifs
            · exact pesoTf_nonneg hV _ _
            · exact le_refl 0
        · rw [if_neg hpa]
          apply Finset.sum_nonneg
          intro l _
          apply mul_nonneg hPV
          split_ifs
          · exact pesoTf_nonneg hV _ _
          · exact le_refl 0
      have hnc := nucleo_cru HS hV ht h2 Q hIJ hne
        (fun p => theta0 s.1.1 p (retaMem s.1.2.2 p) (prodTup s.1.2.1 : ℤ)) (O.admBI Dd s.1)
        (hadmI I' hIJ hne)
      have hist := sup_mem_of_nonempty hne
      have hQr : (Q.card : ℝ) ≤ B := by exact_mod_cast hQB
      have hpow : ((Q.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) ≤
          (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card := by
        push_cast
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (Q.card : ℝ) ^ I'.card ≤ (1 + (B : ℝ)) ^ I'.card :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
          _ ≤ (1 + (B : ℝ)) ^ O.J.card :=
              pow_le_pow_right₀ (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
                (Finset.card_le_card hIJ)
      have hexp : Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ Real.exp (-Λ / 4) := by
        apply Real.exp_le_exp.mpr
        have := hlam _ (hIJ hist); linarith
      have hbound : 2 * (Q.card : ℝ) + ((Q.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) *
          Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ K0 := by
        rw [hK0]
        have h1 := mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        nlinarith
      calc ∑ a ∈ (Afam O.α O.x O.J).filter
            (fun a => O.J.filter (fun j => ∃ ℓ, (aExt a j, ℓ) ∈ s.1.2.2) = I'),
            ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0)
          ≤ (∏ i ∈ I', 1 / O.Vi i) * ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            (if O.admBI Dd s.1 l a ∧ ∀ i ∈ I', aExt a i ∈ Q then O.pesoTf I' (O.tfv I' a) else 0) := hfib
        _ ≤ (∏ i ∈ I', 1 / O.Vi i) * K0 := mul_le_mul_of_nonneg_left (hnc.trans hbound) hPV
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.kBrutoI Dd s c s'‖
      ≤ 2 ^ O.J.card * (16 / ((O.nA + 1 : ℝ) ^ O.J.card)) *
        ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1), w a * (if O.admBI Dd s.1 l a then 1 else 0) :=
        hstep2
    _ ≤ 2 ^ O.J.card * (16 / ((O.nA + 1 : ℝ) ^ O.J.card)) * ((∏ i ∈ O.J, (1 + 1 / O.Vi i)) * K0) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = _ := by
        rw [hK0]
        field_simp

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.kBruto_eq_transK
#print axioms H1Lichtman.DadosOp.fase_de_adm
#print axioms H1Lichtman.DadosOp.peso_pend
#print axioms H1Lichtman.DadosOp.linha_brutoI
