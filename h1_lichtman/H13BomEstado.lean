/-
# Os estados bons de Lichtman §9.3: r_v, os testes (9.15)–(9.16) e (9.17) por intervalos
#   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" e "pode continuar". Este arquivo: a seção 9.3 de Lichtman
  (arXiv 2611.28392). A cota (9.17) da medida dos r ruins é escrita como majoração do indicador de
  estado ruim por uma soma ponderada de indicadores de intervalos de r, com comprimento total
  explícito; é a forma que a contagem por intervalos da seção 10 (Cor. 10.1, intervalo I₃ em r) usa.

DEFINIÇÕES
  rV v           = x₀/x, com y·x₀ ≡ 1 (mod x), 0 ≤ x₀ < x  (a inversa modular normalizada r_v).
  indI a b r     = [a ≤ r ≤ b];  cob n δ r = Σ_{0 ≤ j ≤ n} indI((j−δ)/n, (j+δ)/n, r);
  lenCob n δ     = Σ_{0 ≤ j ≤ n} 2δ/n  (o comprimento total dos intervalos de cob).
  Para uma família t de tuplas (o c do estado) e uma posição l: d_l = ∏(t sem a posição l).
  teste1 t r     : ‖m·d_l·r‖ > Y^{−7/10} para toda posição l e todo 1 ≤ m ≤ Y^{1/5}   ((9.15)).
  prodsZ I i*    = {∏_{i ∈ I∖{i*}} q_i : q_i ∈ 𝒫_i};  escT I = as escolhas T_f = (p_i)_{i ∈ J∖I},
  pesoTf I T_f   = ∏_{i ∈ J∖I} 1/(p_i V_i).
  TfRuim I t r T_f: há (l, Z), (l', Z') com d_l·Z ≠ d_{l'}·Z' e ‖(d_l Z − d_{l'} Z')·T_f·r‖ < 100e^{−λ_{i*}}.
  teste2 t r     : para todo I ⊆ J não vazio, i* = max I, o peso dos T_f ruins é ≤ e^{−λ_{i*}/4}
                   ((9.16)).
  bomR t r = teste1 ∧ teste2;  bomL s = bomR (t de s) (r_v de s).
  maj1, maj2     : as somas de indicadores de intervalos que cobrem as falhas dos dois testes
                   (a segunda com o fator e^{λ/4} de Markov e os pesos de T_f).
  len1, len2     : os comprimentos ponderados correspondentes.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `rV_nonneg`, `rV_le_one` : 0 ≤ r_v ≤ 1.
  * `cob_ge` : se n ≥ 1, 0 ≤ r ≤ 1, δ < 1 e |n·r − k| ≤ δ para algum inteiro k, então cob n δ r ≥ 1.
  * `lenCob_le` : lenCob n δ ≤ 4δ  (n ≥ 1, δ ≥ 0).
  * `soma_pesoTf` : Σ_{T_f} pesoTf = 1  (V_i > 0).
  * `domina_ruim` : se t é família de tuplas, 0 ≤ r ≤ 1, Y^{−7/10} < 1 e 100e^{−λ_{i*}} < 1, então
        [estado ruim] ≤ maj1 t r + maj2 t r   (o indicador de ruim é majorado pelos intervalos).
  * `len1_le` : len1 t ≤ 4·(nA+1)^k·Y^{1/5}·Y^{−7/10}   (Y > 0).
  * `len2_le` : len2 t ≤ Σ_{I} 400·(nA+1)^{2k}·#prodsZ(I)²·e^{−3λ_{i*}/4}   (V_i > 0).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * Y^{−7/10} < 1 e 100e^{−λ} < 1 vêm de Y ≥ e^{L^α}/4 e λ ≥ L^α (Lichtman (3.1), (6.1)).
-/
import H13Montagem9
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. A inversa modular normalizada -/

/-- `r_v = x₀/x`, com `y·x₀ ≡ 1 (mod x)` e `0 ≤ x₀ < x`. -/
noncomputable def rV (v : ℕ × ℕ) : ℝ := ((((v.2 : ZMod v.1)⁻¹).val : ℕ) : ℝ) / v.1

theorem rV_nonneg (v : ℕ × ℕ) : 0 ≤ rV v := by unfold rV; positivity

theorem rV_le_one (v : ℕ × ℕ) : rV v ≤ 1 := by
  unfold rV
  by_cases h : v.1 = 0
  · have h0 : ((v.1 : ℕ) : ℝ) = 0 := by exact_mod_cast h
    rw [h0, div_zero]; norm_num
  · haveI : NeZero v.1 := ⟨h⟩
    rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)]
    exact_mod_cast (ZMod.val_lt _).le

/-! ## 2. Cobertura de {r : ‖n·r‖ ≤ δ} por intervalos -/

open Classical in
/-- `[a ≤ r ≤ b]`. -/
noncomputable def indI (a b r : ℝ) : ℝ := if a ≤ r ∧ r ≤ b then 1 else 0

theorem indI_nonneg (a b r : ℝ) : 0 ≤ indI a b r := by
  unfold indI; split_ifs <;> norm_num

/-- Os intervalos `[(j−δ)/n, (j+δ)/n]`, `0 ≤ j ≤ n`, que cobrem `{r ∈ [0,1] : ‖n r‖ ≤ δ}`. -/
noncomputable def cob (n : ℕ) (δ r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (0 : ℤ) n, indI (((j : ℝ) - δ) / n) (((j : ℝ) + δ) / n) r

/-- O comprimento total dos intervalos de `cob`. -/
noncomputable def lenCob (n : ℕ) (δ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc (0 : ℤ) n, ((((j : ℝ) + δ) / n) - (((j : ℝ) - δ) / n))

theorem cob_nonneg (n : ℕ) (δ r : ℝ) : 0 ≤ cob n δ r :=
  Finset.sum_nonneg fun _ _ => indI_nonneg _ _ _

/-- **Cobertura**: se `|n r − k| ≤ δ` com `r ∈ [0, 1]` e `δ < 1`, então `cob n δ r ≥ 1`. -/
theorem cob_ge {n : ℕ} (hn : 1 ≤ n) {r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : δ < 1)
    {k : ℤ} (hk : |(n : ℝ) * r - k| ≤ δ) : 1 ≤ cob n δ r := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at hk
  obtain ⟨h1, h2⟩ := hk
  have hnr0 : 0 ≤ (n : ℝ) * r := mul_nonneg hn0.le hr0
  have hnr1 : (n : ℝ) * r ≤ n := by nlinarith
  have hk0 : 0 ≤ k := by
    have h3 : (-1 : ℝ) < k := by linarith
    have h4 : (-1 : ℤ) < k := by exact_mod_cast h3
    omega
  have hkn : k ≤ n := by
    have h3 : (k : ℝ) < n + 1 := by linarith
    have h4 : k < (n : ℤ) + 1 := by exact_mod_cast h3
    omega
  have hmem : k ∈ Finset.Icc (0 : ℤ) n := Finset.mem_Icc.mpr ⟨hk0, hkn⟩
  have hind : indI (((k : ℝ) - δ) / n) (((k : ℝ) + δ) / n) r = 1 := by
    unfold indI
    rw [if_pos]
    constructor
    · rw [div_le_iff₀ hn0]; linarith
    · rw [le_div_iff₀ hn0]; linarith
  calc (1 : ℝ) = indI (((k : ℝ) - δ) / n) (((k : ℝ) + δ) / n) r := hind.symm
    _ ≤ cob n δ r :=
        Finset.single_le_sum (f := fun j : ℤ => indI (((j : ℝ) - δ) / n) (((j : ℝ) + δ) / n) r)
          (fun j _ => indI_nonneg _ _ _) hmem

theorem lenCob_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) : lenCob n δ ≤ 4 * δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lenCob
  have e : ∀ j : ℤ, (((j : ℝ) + δ) / n) - (((j : ℝ) - δ) / n) = 2 * δ / n := by
    intro j; field_simp; ring
  simp_rw [e]
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have hc : (((n : ℤ) + 1 - 0).toNat : ℝ) = n + 1 := by
    have h' : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
    rw [h']; push_cast; ring
  rw [hc]
  have h2 : ((n : ℝ) + 1) * (2 * δ / n) = 2 * δ * ((n + 1) / n) := by
    field_simp
  rw [h2]
  have h3 : ((n : ℝ) + 1) / n ≤ 2 := by
    rw [div_le_iff₀ hn0]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith

namespace DadosOp

variable (O : DadosOp)

/-! ## 3. Os testes (9.15) e (9.16) -/

/-- **Teste 1 (9.15)**: `‖m·d_l·r‖ > Y^{−7/10}` para toda posição `l` e `1 ≤ m ≤ Y^{1/5}`. -/
def teste1 (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : Prop :=
  ∀ l : O.J → Fin (O.nA + 1), ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ O.Y ^ (1 / 5 : ℝ) →
    ∀ k : ℤ, O.Y ^ (-(7 / 10 : ℝ)) < |(m : ℝ) * prodTup (dPos t l) * r - k|

/-- Os produtos `Z = ∏_{i ∈ I∖{i*}} q_i`, `q_i ∈ 𝒫_i`. -/
noncomputable def prodsZ (I : Finset ℕ) (ist : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun i : (I.erase ist : Finset ℕ) => Pint O.α O.x i)).image
    (fun z => ∏ i, z i)

/-- As escolhas `T_f = (p_i)_{i ∈ J∖I}`, `p_i ∈ 𝒫_i`. -/
noncomputable def escT (I : Finset ℕ) : Finset ((O.J \ I : Finset ℕ) → ℕ) :=
  Fintype.piFinset (fun i : (O.J \ I : Finset ℕ) => Pint O.α O.x i)

/-- O peso `∏_{i ∈ J∖I} 1/(p_i V_i)` de `T_f`. -/
noncomputable def pesoTf (I : Finset ℕ) (tf : (O.J \ I : Finset ℕ) → ℕ) : ℝ :=
  ∏ i : (O.J \ I : Finset ℕ), O.wP i (tf i)

/-- `T_f` é ruim para `(t, r)` e `I`. -/
def TfRuim (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) : Prop :=
  ∃ l l' : O.J → Fin (O.nA + 1), ∃ Z ∈ O.prodsZ I (I.sup id), ∃ Z' ∈ O.prodsZ I (I.sup id),
    prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' ∧
    ∃ k : ℤ, |(((prodTup (dPos t l) * Z : ℕ) : ℝ) - ((prodTup (dPos t l') * Z' : ℕ) : ℝ)) *
      ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ) * r - k| < 100 * Real.exp (-lam O.α O.x (I.sup id))

open Classical in
/-- **Teste 2 (9.16)**: o peso dos `T_f` ruins é no máximo `e^{−λ_{i*}/4}`. -/
def teste2 (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : Prop :=
  ∀ I ∈ O.J.powerset, I.Nonempty →
    ∑ tf ∈ O.escT I, (if O.TfRuim I t r tf then O.pesoTf I tf else 0)
      ≤ Real.exp (-lam O.α O.x (I.sup id) / 4)

/-- Bom em função de `(t, r)`. -/
def bomR (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : Prop := O.teste1 t r ∧ O.teste2 t r

/-- **O predicado de bom estado** de Lichtman §9.3. -/
def bomL (s : O.Est) : Prop := O.bomR s.2 (rV s.1)

/-! ## 4. As majorantes por intervalos -/

/-- Os intervalos que cobrem as falhas do teste 1. -/
noncomputable def maj1 (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
    cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ))) r

/-- `|d_l Z − d_{l'} Z'|·T`. -/
def nPar (t : O.J → Fin (O.nA + 1) → ℕ) (l l' : O.J → Fin (O.nA + 1)) (Z Z' T : ℕ) : ℕ :=
  (((prodTup (dPos t l) * Z : ℕ) : ℤ) - ((prodTup (dPos t l') * Z' : ℕ) : ℤ)).natAbs * T

open Classical in
/-- A soma sobre os pares de escolhas `(l, Z) ≠ (l', Z')` para um `T_f`. -/
noncomputable def somaPar (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) (r : ℝ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ l' : O.J → Fin (O.nA + 1),
    ∑ Z ∈ O.prodsZ I (I.sup id), ∑ Z' ∈ O.prodsZ I (I.sup id),
      (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
        cob (O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i)) (100 * Real.exp (-lam O.α O.x (I.sup id))) r
      else 0)

/-- Os intervalos que cobrem as falhas do teste 2 (com o fator de Markov `e^{λ/4}`). -/
noncomputable def maj2 (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : ℝ :=
  ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
    Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.somaPar I t tf r

/-- O comprimento ponderado dos intervalos de `maj1`. -/
noncomputable def len1 (t : O.J → Fin (O.nA + 1) → ℕ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
    lenCob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ)))

open Classical in
/-- O comprimento dos intervalos de `somaPar`. -/
noncomputable def lenPar (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), ∑ l' : O.J → Fin (O.nA + 1),
    ∑ Z ∈ O.prodsZ I (I.sup id), ∑ Z' ∈ O.prodsZ I (I.sup id),
      (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
        lenCob (O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i)) (100 * Real.exp (-lam O.α O.x (I.sup id)))
      else 0)

/-- O comprimento ponderado dos intervalos de `maj2`. -/
noncomputable def len2 (t : O.J → Fin (O.nA + 1) → ℕ) : ℝ :=
  ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
    Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf

variable {O}

/-! ## 5. Positividade e pesos -/

theorem pesoTf_nonneg (hV : ∀ i ∈ O.J, 0 < O.Vi i) (I : Finset ℕ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) : 0 ≤ O.pesoTf I tf := by
  unfold pesoTf
  exact Finset.prod_nonneg fun (i : (O.J \ I : Finset ℕ)) _ =>
    wP_nonneg (hV i (Finset.mem_sdiff.mp i.2).1) _

theorem soma_pesoTf (hV : ∀ i ∈ O.J, 0 < O.Vi i) (I : Finset ℕ) :
    ∑ tf ∈ O.escT I, O.pesoTf I tf = 1 := by
  unfold escT pesoTf
  rw [← Finset.prod_univ_sum (t := fun i : (O.J \ I : Finset ℕ) => Pint O.α O.x i)
    (f := fun i p => O.wP i p)]
  exact Finset.prod_eq_one fun i _ => soma_wP (hV i (Finset.mem_sdiff.mp i.2).1)

theorem maj1_nonneg (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) : 0 ≤ O.maj1 t r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cob_nonneg _ _ _

theorem somaPar_nonneg (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ)
    (tf : (O.J \ I : Finset ℕ) → ℕ) (r : ℝ) : 0 ≤ O.somaPar I t tf r := by
  unfold somaPar
  refine Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun l' _ =>
    Finset.sum_nonneg fun Z _ => Finset.sum_nonneg fun Z' _ => ?_
  split_ifs
  · exact cob_nonneg _ _ _
  · exact le_refl 0

theorem maj2_nonneg (hV : ∀ i ∈ O.J, 0 < O.Vi i) (t : O.J → Fin (O.nA + 1) → ℕ) (r : ℝ) :
    0 ≤ O.maj2 t r := by
  unfold maj2
  refine Finset.sum_nonneg fun I _ => mul_nonneg (Real.exp_pos _).le ?_
  exact Finset.sum_nonneg fun tf _ =>
    mul_nonneg (pesoTf_nonneg hV I tf) (somaPar_nonneg I t tf r)

theorem prod_tf_pos {I : Finset ℕ} {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) :
    0 < ∏ i : (O.J \ I : Finset ℕ), tf i :=
  Finset.prod_pos fun (i : (O.J \ I : Finset ℕ)) _ =>
    (prime_of_mem_Pint (Fintype.mem_piFinset.mp htf i)).pos

/-! ## 6. O indicador de ruim é majorado pelos intervalos -/

/-- Um `T_f` ruim dá `somaPar ≥ 1`. -/
theorem somaPar_ge (I : Finset ℕ) {t : O.J → Fin (O.nA + 1) → ℕ}
    {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ : 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1) (h : O.TfRuim I t r tf) :
    1 ≤ O.somaPar I t tf r := by
  obtain ⟨l, l', Z, hZ, Z', hZ', hne, k, hk⟩ := h
  set δ := 100 * Real.exp (-lam O.α O.x (I.sup id)) with hδdef
  set T := ∏ i : (O.J \ I : Finset ℕ), tf i with hTdef
  have hT : 0 < T := prod_tf_pos htf
  set A : ℝ := ((prodTup (dPos t l) * Z : ℕ) : ℝ) - ((prodTup (dPos t l') * Z' : ℕ) : ℝ) with hA
  have hD : (((prodTup (dPos t l) * Z : ℕ) : ℤ) - ((prodTup (dPos t l') * Z' : ℕ) : ℤ)) ≠ 0 := by
    intro h0; apply hne; exact_mod_cast sub_eq_zero.mp h0
  have hn : 1 ≤ O.nPar t l l' Z Z' T := by
    unfold nPar
    have h1 := Int.natAbs_pos.mpr hD
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h1.ne' hT.ne')
  have hnR : ((O.nPar t l l' Z Z' T : ℕ) : ℝ) = |A| * (T : ℝ) := by
    unfold nPar
    rw [hA, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    push_cast
    ring
  have hcob : 1 ≤ cob (O.nPar t l l' Z Z' T) δ r := by
    rcases le_or_gt 0 A with hA0 | hA0
    · refine cob_ge hn hr0 hr1 hδ (k := k) ?_
      rw [hnR, abs_of_nonneg hA0]; exact hk.le
    · refine cob_ge hn hr0 hr1 hδ (k := -k) ?_
      rw [hnR, abs_of_neg hA0]
      have e : -A * (T : ℝ) * r - ((-k : ℤ) : ℝ) = -(A * (T : ℝ) * r - k) := by push_cast; ring
      rw [e, abs_neg]; exact hk.le
  have hnn : ∀ (l₁ l₂ : O.J → Fin (O.nA + 1)) (Z₁ Z₂ : ℕ),
      0 ≤ (if prodTup (dPos t l₁) * Z₁ ≠ prodTup (dPos t l₂) * Z₂ then
        cob (O.nPar t l₁ l₂ Z₁ Z₂ T) δ r else 0) := by
    intro l₁ l₂ Z₁ Z₂; split_ifs
    · exact cob_nonneg _ _ _
    · exact le_refl 0
  have hif : (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
      cob (O.nPar t l l' Z Z' T) δ r else 0) = cob (O.nPar t l l' Z Z' T) δ r := if_pos hne
  unfold somaPar
  calc (1 : ℝ) ≤ cob (O.nPar t l l' Z Z' T) δ r := hcob
    _ = (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
          cob (O.nPar t l l' Z Z' T) δ r else 0) := hif.symm
    _ ≤ ∑ Z₂ ∈ O.prodsZ I (I.sup id), (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z₂ then
          cob (O.nPar t l l' Z Z₂ T) δ r else 0) :=
        Finset.single_le_sum (fun Z₂ _ => hnn l l' Z Z₂) hZ'
    _ ≤ ∑ Z₁ ∈ O.prodsZ I (I.sup id), ∑ Z₂ ∈ O.prodsZ I (I.sup id),
          (if prodTup (dPos t l) * Z₁ ≠ prodTup (dPos t l') * Z₂ then
            cob (O.nPar t l l' Z₁ Z₂ T) δ r else 0) :=
        Finset.single_le_sum (fun Z₁ _ => Finset.sum_nonneg fun Z₂ _ => hnn l l' Z₁ Z₂) hZ
    _ ≤ ∑ l₂ : O.J → Fin (O.nA + 1), ∑ Z₁ ∈ O.prodsZ I (I.sup id),
          ∑ Z₂ ∈ O.prodsZ I (I.sup id),
          (if prodTup (dPos t l) * Z₁ ≠ prodTup (dPos t l₂) * Z₂ then
            cob (O.nPar t l l₂ Z₁ Z₂ T) δ r else 0) :=
        Finset.single_le_sum (fun l₂ _ => Finset.sum_nonneg fun Z₁ _ =>
          Finset.sum_nonneg fun Z₂ _ => hnn l l₂ Z₁ Z₂) (Finset.mem_univ l')
    _ ≤ ∑ l₁ : O.J → Fin (O.nA + 1), ∑ l₂ : O.J → Fin (O.nA + 1),
          ∑ Z₁ ∈ O.prodsZ I (I.sup id), ∑ Z₂ ∈ O.prodsZ I (I.sup id),
          (if prodTup (dPos t l₁) * Z₁ ≠ prodTup (dPos t l₂) * Z₂ then
            cob (O.nPar t l₁ l₂ Z₁ Z₂ T) δ r else 0) :=
        Finset.single_le_sum (fun l₁ _ => Finset.sum_nonneg fun l₂ _ =>
          Finset.sum_nonneg fun Z₁ _ => Finset.sum_nonneg fun Z₂ _ => hnn l₁ l₂ Z₁ Z₂)
          (Finset.mem_univ l)

/-- **(9.17) por intervalos**: o indicador de estado ruim é majorado por `maj1 + maj2`. -/
theorem domina_ruim (hV : ∀ i ∈ O.J, 0 < O.Vi i) {t : O.J → Fin (O.nA + 1) → ℕ}
    (ht : t ∈ O.Tup (O.nA + 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hδ₁ : O.Y ^ (-(7 / 10 : ℝ)) < 1)
    (hδ₂ : ∀ I ∈ O.J.powerset, I.Nonempty → 100 * Real.exp (-lam O.α O.x (I.sup id)) < 1)
    (h : ¬ O.bomR t r) : 1 ≤ O.maj1 t r + O.maj2 t r := by
  classical
  have hm1 := maj1_nonneg t r (O := O)
  have hm2 := maj2_nonneg hV t r
  unfold bomR at h
  rcases not_and_or.mp h with h1 | h2
  · unfold teste1 at h1
    push_neg at h1
    obtain ⟨l, m, hm1', hmY, k, hk⟩ := h1
    have hd : 0 < prodTup (dPos t l) := prodTup_pos (dPos_mem_Tup ht l)
    have hn : 1 ≤ m * prodTup (dPos t l) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hd.ne')
    have hc := cob_ge hn hr0 hr1 hδ₁ (k := k) (by push_cast; exact hk)
    have hmmem : m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊ :=
      Finset.mem_Icc.mpr ⟨hm1', Nat.le_floor hmY⟩
    have h1' : cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ))) r ≤ O.maj1 t r := by
      unfold maj1
      refine le_trans ?_ (Finset.single_le_sum
        (fun l _ => Finset.sum_nonneg fun _ _ => cob_nonneg _ _ _) (Finset.mem_univ l))
      exact Finset.single_le_sum
        (f := fun m => cob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ))) r)
        (fun m _ => cob_nonneg _ _ _) hmmem
    linarith
  · unfold teste2 at h2
    push_neg at h2
    obtain ⟨I, hIJ, hIne, hlt⟩ := h2
    have hδ := hδ₂ I hIJ hIne
    have hterm : ∀ tf ∈ O.escT I, (if O.TfRuim I t r tf then O.pesoTf I tf else 0)
        ≤ O.pesoTf I tf * O.somaPar I t tf r := by
      intro tf htf
      split_ifs with hr
      · have := somaPar_ge I htf hr0 hr1 hδ hr
        have hw := pesoTf_nonneg hV I tf
        nlinarith
      · exact mul_nonneg (pesoTf_nonneg hV I tf) (somaPar_nonneg I t tf r)
    have hsum := Finset.sum_le_sum hterm
    have hexp : Real.exp (lam O.α O.x (I.sup id) / 4) *
        Real.exp (-lam O.α O.x (I.sup id) / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hIterm : 1 ≤ Real.exp (lam O.α O.x (I.sup id) / 4) *
        ∑ tf ∈ O.escT I, O.pesoTf I tf * O.somaPar I t tf r := by
      have hpos := Real.exp_pos (lam O.α O.x (I.sup id) / 4)
      calc (1 : ℝ) = Real.exp (lam O.α O.x (I.sup id) / 4) *
            Real.exp (-lam O.α O.x (I.sup id) / 4) := hexp.symm
        _ ≤ Real.exp (lam O.α O.x (I.sup id) / 4) *
            ∑ tf ∈ O.escT I, O.pesoTf I tf * O.somaPar I t tf r :=
          mul_le_mul_of_nonneg_left (hlt.le.trans hsum) hpos.le
    have hImem : I ∈ O.J.powerset.filter (fun I => I.Nonempty) :=
      Finset.mem_filter.mpr ⟨hIJ, hIne⟩
    have h2' : Real.exp (lam O.α O.x (I.sup id) / 4) *
        ∑ tf ∈ O.escT I, O.pesoTf I tf * O.somaPar I t tf r ≤ O.maj2 t r := by
      unfold maj2
      exact Finset.single_le_sum
        (f := fun I => Real.exp (lam O.α O.x (I.sup id) / 4) *
          ∑ tf ∈ O.escT I, O.pesoTf I tf * O.somaPar I t tf r)
        (fun I _ => mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun tf _ =>
          mul_nonneg (pesoTf_nonneg hV I tf) (somaPar_nonneg I t tf r))) hImem
    linarith

/-! ## 7. Os comprimentos -/

theorem len1_le (hY : 0 < O.Y) {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) :
    O.len1 t ≤ 4 * ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) *
      O.Y ^ (-(7 / 10 : ℝ)) := by
  have hδ0 : 0 ≤ O.Y ^ (-(7 / 10 : ℝ)) := Real.rpow_nonneg hY.le _
  have hY5 : 0 ≤ O.Y ^ (1 / 5 : ℝ) := Real.rpow_nonneg hY.le _
  unfold len1
  have hterm : ∀ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
      lenCob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ)))
        ≤ O.Y ^ (1 / 5 : ℝ) * (4 * O.Y ^ (-(7 / 10 : ℝ))) := by
    intro l
    have hd : 0 < prodTup (dPos t l) := prodTup_pos (dPos_mem_Tup ht l)
    calc ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
          lenCob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ)))
        ≤ ∑ _m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊, 4 * O.Y ^ (-(7 / 10 : ℝ)) := by
          refine Finset.sum_le_sum fun m hm => lenCob_le ?_ hδ0
          have hm1 := (Finset.mem_Icc.mp hm).1
          exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hd.ne')
      _ = (⌊O.Y ^ (1 / 5 : ℝ)⌋₊ : ℝ) * (4 * O.Y ^ (-(7 / 10 : ℝ))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ O.Y ^ (1 / 5 : ℝ) * (4 * O.Y ^ (-(7 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hY5) (by positivity)
  calc ∑ l : O.J → Fin (O.nA + 1), ∑ m ∈ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊,
        lenCob (m * prodTup (dPos t l)) (O.Y ^ (-(7 / 10 : ℝ)))
      ≤ ∑ _l : O.J → Fin (O.nA + 1), O.Y ^ (1 / 5 : ℝ) * (4 * O.Y ^ (-(7 / 10 : ℝ))) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = 4 * ((O.nA + 1 : ℕ) : ℝ) ^ O.J.card * O.Y ^ (1 / 5 : ℝ) * O.Y ^ (-(7 / 10 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

theorem lenPar_le (I : Finset ℕ) (t : O.J → Fin (O.nA + 1) → ℕ) {tf : (O.J \ I : Finset ℕ) → ℕ}
    (htf : tf ∈ O.escT I) :
    O.lenPar I t tf ≤ ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
      ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 * (4 * (100 * Real.exp (-lam O.α O.x (I.sup id)))) := by
  set δ := 100 * Real.exp (-lam O.α O.x (I.sup id)) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hT := prod_tf_pos htf
  have hterm : ∀ (l l' : O.J → Fin (O.nA + 1)) (Z Z' : ℕ),
      (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
        lenCob (O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i)) δ else 0) ≤ 4 * δ := by
    intro l l' Z Z'
    split_ifs with hne
    · refine lenCob_le ?_ hδ0
      have hD : (((prodTup (dPos t l) * Z : ℕ) : ℤ) - ((prodTup (dPos t l') * Z' : ℕ) : ℤ)) ≠ 0 := by
        intro h0; apply hne; exact_mod_cast sub_eq_zero.mp h0
      unfold nPar
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Int.natAbs_pos.mpr hD).ne' hT.ne')
    · linarith
  unfold lenPar
  calc ∑ l : O.J → Fin (O.nA + 1), ∑ l' : O.J → Fin (O.nA + 1),
        ∑ Z ∈ O.prodsZ I (I.sup id), ∑ Z' ∈ O.prodsZ I (I.sup id),
          (if prodTup (dPos t l) * Z ≠ prodTup (dPos t l') * Z' then
            lenCob (O.nPar t l l' Z Z' (∏ i : (O.J \ I : Finset ℕ), tf i)) δ else 0)
      ≤ ∑ _l : O.J → Fin (O.nA + 1), ∑ _l' : O.J → Fin (O.nA + 1),
        ∑ _Z ∈ O.prodsZ I (I.sup id), ∑ _Z' ∈ O.prodsZ I (I.sup id), 4 * δ :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ =>
          Finset.sum_le_sum fun Z _ => Finset.sum_le_sum fun Z' _ => hterm l l' Z Z'
    _ = ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
          (4 * δ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        ring

theorem len2_le (hV : ∀ i ∈ O.J, 0 < O.Vi i) (t : O.J → Fin (O.nA + 1) → ℕ) :
    O.len2 t ≤ ∑ I ∈ O.J.powerset.filter (fun I => I.Nonempty),
      400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
        Real.exp (-(3 / 4) * lam O.α O.x (I.sup id)) := by
  unfold len2
  refine Finset.sum_le_sum fun I _ => ?_
  set B := ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
    (4 * (100 * Real.exp (-lam O.α O.x (I.sup id)))) with hB
  have hin : ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf ≤ B := by
    calc ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf
        ≤ ∑ tf ∈ O.escT I, O.pesoTf I tf * B :=
          Finset.sum_le_sum fun tf htf =>
            mul_le_mul_of_nonneg_left (lenPar_le I t htf) (pesoTf_nonneg hV I tf)
      _ = B := by rw [← Finset.sum_mul, soma_pesoTf hV I, one_mul]
  have hpos := Real.exp_pos (lam O.α O.x (I.sup id) / 4)
  calc Real.exp (lam O.α O.x (I.sup id) / 4) * ∑ tf ∈ O.escT I, O.pesoTf I tf * O.lenPar I t tf
      ≤ Real.exp (lam O.α O.x (I.sup id) / 4) * B := mul_le_mul_of_nonneg_left hin hpos.le
    _ = 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
          Real.exp (-(3 / 4) * lam O.α O.x (I.sup id)) := by
        rw [hB]
        have e : Real.exp (lam O.α O.x (I.sup id) / 4) * Real.exp (-lam O.α O.x (I.sup id))
            = Real.exp (-(3 / 4) * lam O.α O.x (I.sup id)) := by
          rw [← Real.exp_add]; ring_nf
        calc Real.exp (lam O.α O.x (I.sup id) / 4) *
              (((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) * ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
                (4 * (100 * Real.exp (-lam O.α O.x (I.sup id)))))
            = 400 * ((O.nA + 1 : ℕ) : ℝ) ^ (2 * O.J.card) *
                ((O.prodsZ I (I.sup id)).card : ℝ) ^ 2 *
                (Real.exp (lam O.α O.x (I.sup id) / 4) * Real.exp (-lam O.α O.x (I.sup id))) := by
              ring
          _ = _ := by rw [e]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.cob_ge
#print axioms H1Lichtman.lenCob_le
#print axioms H1Lichtman.DadosOp.domina_ruim
#print axioms H1Lichtman.DadosOp.len1_le
#print axioms H1Lichtman.DadosOp.len2_le
