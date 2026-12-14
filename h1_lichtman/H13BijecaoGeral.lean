/-
# A bijeção passeios ↔ histórias com memória para um peso de nascimento qualquer   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (d) da etapa 1.3 (média nas bases): para comparar os
  nascimentos verdadeiros [p | x] com os médios 1/(p+1), os dois momentos são escritos como somas de
  passeios sem memória; a reta guardada passa a ser um fator do passeio.

DEFINIÇÕES
  estadosL Dd = os estados (v, t) da caixa sem a condição ∏t | x;  KwL = a aresta de transM sem a
  memória;  passeioL = o passeio abstrato;  PsiG bw = o termo do passeio: KwL em cada aresta, bw nas
  entradas iniciais e os fatores dos primos que chegam com a memória canônica;  PhiG bw = o termo do
  momento numa história;  histF, histG = a história canônica de um passeio.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `ini_geral`, `transM_KwL` : os fatores da história em termos do passeio.
  * `phiG_can` : o termo da história canônica é V^{−(nA+1)} vezes o termo do passeio.
  * `hist_eq_can` : uma história de peso não nulo é a história canônica do seu passeio.
  * `momento_geral_eq` : momento(bw, N, v₀) = V^{−(nA+1)}·Σ_{f, g} PsiG bw (f, g), para qualquer bw.

HIPÓTESES (não provadas aqui)
  * `HipSup`, V_i > 0, B ≥ N·|J|.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1); B é um parâmetro nosso.
-/
import H13Bijecao
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defs
variable (O : DadosOp)

/-- Os estados de passeio sem a divisibilidade `∏t | x`. -/
noncomputable def estadosL (Dd : ℝ) : Finset O.Est :=
  ((Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ×ˢ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊) ×ˢ
    O.Tup (O.nA + 1)).filter (fun s => Nat.Coprime s.1.1 s.1.2)

open Classical in
/-- O núcleo de uma aresta sem memória: as condições e o peso de `transM` fora a memória e os
fatores dos primos que chegam. -/
noncomputable def KwL (Dd : ℝ) (s : O.Est) (l : O.J → Fin (O.nA + 1)) (s' : O.Est) : ℂ :=
  if compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧ (prodTup (dPos s.2 l) : ℝ) < 2 * Dd ∧
      (prodTup (dPos s.2 l) : ℤ) ∣ detN s.1 s'.1 ∧ O.bomL s ∧ O.bomL s' then
    ((1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd l s s' : ℝ) : ℂ) *
      Hmin O.L O.A₀ O.Y (detN s.1 s'.1 / (prodTup (dPos s.2 l) : ℤ)) (aProd (bPos s'.2 l))
        (aProd (bPos s.2 l))
  else 0

open Classical in
/-- O termo do momento com peso de nascimento `bw` numa história `(F, G)`. -/
noncomputable def PhiG (bw : ℕ → ℕ × ℕ → ℝ) (Dd : ℝ) (B N : ℕ) (v₀ : ℕ × ℕ)
    (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha) : ℂ :=
  pesoH (fun s => ((O.ini bw v₀ s.1 : ℝ) : ℂ)) (fun _ s c s' => O.transM bw Dd s.1 c s'.1)
      (fun s => ((O.fim v₀ s.1 : ℝ) : ℂ)) F G *
    (if distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) then 1 else 0)

end defs

theorem mem_estadosL {Dd : ℝ} {s : O.Est} :
    s ∈ O.estadosL Dd ↔ O.condEst Dd s.1 ∧ s.2 ∈ O.Tup (O.nA + 1) := by
  unfold estadosL condEst
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

/-- O passeio abstrato de um passeio sem divisibilidade. -/
noncomputable def passeioL {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) : O.Passeio where
  N := N
  T := fun k => if h : k ≤ N then (f ⟨k, by omega⟩).1.2 else (f (Fin.last N)).1.2
  L := fun k => if h : k < N then g ⟨k, h⟩ else fun _ => 0
  V := fun k => if h : k ≤ N then (f ⟨k, by omega⟩).1.1 else (f (Fin.last N)).1.1
  hT := by
    intro k hk
    simp only [dif_pos hk]
    exact (mem_estadosL.mp (f _).2).2
  hc := by
    intro k hk
    simp only [dif_pos hk, dif_pos hk.le, dif_pos (show k + 1 ≤ N by omega)]
    exact hc ⟨k, hk⟩

open Classical in
/-- **O termo de um passeio com peso de nascimento `bw`**: as arestas `KwL`, os pesos `bw` das
entradas iniciais e, em cada passo, os fatores dos primos que chegam com a memória canônica. -/
noncomputable def PsiG (bw : ℕ → ℕ × ℕ → ℝ) (Dd : ℝ) (N : ℕ) (v₀ : ℕ × ℕ)
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1))) : ℂ :=
  if hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2 then
    (if (f 0).1.1 = v₀ then (1 : ℂ) else 0) * (if (f (Fin.last N)).1.1 = v₀ then (1 : ℂ) else 0) *
    (((∏ i : O.J, ∏ j : Fin (O.nA + 1), bw ((f 0).1.2 i j) v₀ : ℝ)) : ℂ) *
    ∏ e : Fin N, (O.KwL Dd (f e.castSucc).1 (g e) (f e.succ).1 *
      (((∏ i : O.J, fatorChega bw ((passeioL f g hc).memG (passeioL f g hc).Scan e.1)
        ((f e.succ).1.2 i (g e i)) (f e.succ).1.1 : ℝ)) : ℂ))
  else 0

/-! ## 1. Os fatores de uma história em termos do passeio -/

open Classical in
theorem ini_geral (hV : ∀ i ∈ O.J, 0 < O.Vi i) (bw : ℕ → ℕ × ℕ → ℝ) (v₀ : ℕ × ℕ) (σ : O.EstM) :
    O.ini bw v₀ σ = if σ.1 = v₀ ∧ σ.2.2 = ∅ then
      (O.V ^ (O.nA + 1))⁻¹ * ∏ i : O.J, ∏ j : Fin (O.nA + 1), bw (σ.2.1 i j) v₀ else 0 := by
  unfold ini
  split_ifs
  · have e : ∀ i : O.J, ∏ j : Fin (O.nA + 1), bw (σ.2.1 i j) v₀ / O.Vi i =
        (1 / O.Vi i) ^ (O.nA + 1) * ∏ j : Fin (O.nA + 1), bw (σ.2.1 i j) v₀ := by
      intro i
      simp only [div_eq_mul_one_div (bw _ _)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    simp_rw [e]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← um_div_V hV, one_div, inv_pow]
  · rfl

open Classical in
theorem transM_KwL (bw : ℕ → ℕ × ℕ → ℝ) (Dd : ℝ) (σ : O.EstM) (c : O.Escolha) (σ' : O.EstM)
    (hm : σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1) :
    O.transM bw Dd σ c σ' = O.KwL Dd (σ.1, σ.2.1) c.1 (σ'.1, σ'.2.1) *
      ((∏ i : O.J, fatorChega bw σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1 : ℝ) : ℂ) := by
  unfold transM KwL
  by_cases h : compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ) ∧
      (prodTup (dPos σ.2.1 c.1) : ℝ) < 2 * Dd ∧ (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
      O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1)
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [if_pos ⟨h1, h2, h3, h4, hm, h5, h6⟩, if_pos ⟨h1, h2, h3, h4, h5, h6⟩]
    push_cast
    ring
  · have hn : ¬ (compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ) ∧
        (prodTup (dPos σ.2.1 c.1) : ℝ) < 2 * Dd ∧ (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
        σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 ∧
        O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1)) := by
      rintro ⟨h1, h2, h3, h4, _, h5, h6⟩
      exact h ⟨h1, h2, h3, h4, h5, h6⟩
    rw [if_neg hn]
    simp only [show (compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos (σ.1, σ.2.1).2 c.1) : ℝ) ∧
        (prodTup (dPos (σ.1, σ.2.1).2 c.1) : ℝ) < 2 * Dd ∧
        (prodTup (dPos (σ.1, σ.2.1).2 c.1) : ℤ) ∣ detN (σ.1, σ.2.1).1 (σ'.1, σ'.2.1).1 ∧
        O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1)) = _ from rfl]
    rw [if_neg h, zero_mul]

/-! ## 2. A história canônica de um passeio -/

theorem mem_estadosM_deL {Dd : ℝ} {B : ℕ} (s : O.estadosL Dd) (P : Finset (ℕ × ℕ))
    (hP : P ∈ O.memorias B) (hcons : O.consist (s.1.1, s.1.2, P)) :
    ((s.1.1, s.1.2, P) : O.EstM) ∈ O.estadosM Dd B := by
  obtain ⟨hce, ht⟩ := mem_estadosL.mp s.2
  unfold estadosM
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨⟨hce.1, hce.2.1⟩, ht, hP⟩, hce.2.2, hcons⟩

section canon
variable {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1)))
  (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2)

theorem passeioL_T (k : ℕ) (hk : k ≤ N) : (passeioL f g hc).T k = (f ⟨k, by omega⟩).1.2 := by
  simp only [passeioL, dif_pos hk]

theorem passeioL_V (k : ℕ) (hk : k ≤ N) : (passeioL f g hc).V k = (f ⟨k, by omega⟩).1.1 := by
  simp only [passeioL, dif_pos hk]

theorem passeioL_L (k : ℕ) (hk : k < N) : (passeioL f g hc).L k = g ⟨k, hk⟩ := by
  simp only [passeioL, dif_pos hk]

theorem consist_canL (HS : O.HipSup) (k : ℕ) (hk : k ≤ N) :
    O.consist ((f ⟨k, by omega⟩).1.1, (f ⟨k, by omega⟩).1.2,
      (passeioL f g hc).memG (passeioL f g hc).Scan k) := by
  refine ⟨fun q hq i j => ?_, fun q hq q' hq' hqq =>
    (passeioL f g hc).memG_unico HS (passeioL f g hc).Scan hk hq hq' hqq⟩
  have := (passeioL f g hc).memG_fora HS (passeioL f g hc).Scan hk hq i j
  rwa [passeioL_T f g hc k hk] at this

end canon

/-- Os estados da história canônica de um passeio. -/
noncomputable def histF (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} (hB : N * O.J.card ≤ B)
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) :
    Fin (N + 1) → O.SM Dd B :=
  fun k => ⟨((f k).1.1, (f k).1.2, (passeioL f g hc).memG (passeioL f g hc).Scan k.1),
    mem_estadosM_deL (f k) _
      (memG_memorias (passeioL f g hc) (passeioL f g hc).Scan (B := B) hB (by
        show k.1 ≤ N; omega))
      (consist_canL f g hc HS k.1 (by omega))⟩

/-- As escolhas da história canônica de um passeio. -/
noncomputable def histG {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) : Fin N → O.Escolha :=
  fun e => (g e, (passeioL f g hc).Scan e.1)

/-- **O termo da história canônica é κ vezes o termo do passeio.** -/
theorem phiG_can (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (bw : ℕ → ℕ × ℕ → ℝ) {Dd : ℝ}
    {B N : ℕ} (hB : N * O.J.card ≤ B) (v₀ : ℕ × ℕ) (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) :
    O.PhiG bw Dd B N v₀ (histF HS hB f g hc) (histG f g hc) =
      (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) * O.PsiG bw Dd N v₀ f g := by
  classical
  set W := passeioL f g hc with hW
  have hcF : ∀ e : Fin N, compat (histG f g hc e).1 (histF HS hB f g hc e.castSucc).1.2.1
      (histF HS hB f g hc e.succ).1.2.1 := hc
  have h0 : (histF HS hB f g hc 0).1.2.2 = ∅ := rfl
  have hm : ∀ e : Fin N, (histF HS hB f g hc e.succ).1.2.2 = O.memNova
      (histF HS hB f g hc e.castSucc).1.2.2 (histG f g hc e) (histF HS hB f g hc e.castSucc).1.1
      (histF HS hB f g hc e.castSucc).1.2.1 (histF HS hB f g hc e.succ).1.2.1 := by
    intro e
    show W.memG W.Scan (e.1 + 1) = O.memNova (W.memG W.Scan e.1) (g e, W.Scan e.1)
      (f e.castSucc).1.1 (f e.castSucc).1.2 (f e.succ).1.2
    rw [Passeio.memG_succ, passeioL_L f g hc e.1 e.2, passeioL_V f g hc e.1 e.2.le,
      passeioL_T f g hc e.1 e.2.le, passeioL_T f g hc (e.1 + 1) e.2]
    rfl
  have hWH : O.passeioH (histF HS hB f g hc) (histG f g hc) hcF = W := by
    refine Passeio.ext' (W := O.passeioH (histF HS hB f g hc) (histG f g hc) hcF) (W' := W) rfl
      ?_ ?_ ?_
    · funext k; rfl
    · funext k; rfl
    · funext k; rfl
  have hSh : Sh (histG f g hc) = W.Scan := by
    funext k
    by_cases hk : k < N
    · unfold Sh; rw [dif_pos hk]; rfl
    · unfold Sh; rw [dif_neg hk]
      symm
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨k', h1, h2, _⟩ := (W.mem_Scan k i).mp hi
      exact hk (by have : W.N = N := rfl; omega)
  have hdist : distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N)
      (histF HS hB f g hc) (histG f g hc)) := by
    apply distintos_de_distAbs (histF HS hB f g hc) (histG f g hc) hcF h0 hm HS
    rw [hWH, hSh]
    exact W.distAbs_Scan HS
  have hNv : (histF HS hB f g hc (Fin.last N)).1.2.2 = ∅ := W.memG_Scan_N
  have hT : ∀ e : Fin N, O.transM bw Dd (histF HS hB f g hc e.castSucc).1 (histG f g hc e)
      (histF HS hB f g hc e.succ).1 = O.KwL Dd (f e.castSucc).1 (g e) (f e.succ).1 *
        ((∏ i : O.J, fatorChega bw (W.memG W.Scan e.1) ((f e.succ).1.2 i (g e i))
          (f e.succ).1.1 : ℝ) : ℂ) :=
    fun e => transM_KwL bw Dd _ _ _ (hm e)
  have hini : O.ini bw v₀ (histF HS hB f g hc 0).1 = if (f 0).1.1 = v₀ then
      (O.V ^ (O.nA + 1))⁻¹ * ∏ i : O.J, ∏ j : Fin (O.nA + 1), bw ((f 0).1.2 i j) v₀ else 0 := by
    rw [ini_geral hV]
    by_cases h1 : (f 0).1.1 = v₀
    · rw [if_pos ⟨h1, h0⟩, if_pos h1]; rfl
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
  have hfim : O.fim v₀ (histF HS hB f g hc (Fin.last N)).1 =
      if (f (Fin.last N)).1.1 = v₀ then 1 else 0 := by
    unfold fim
    by_cases h1 : (f (Fin.last N)).1.1 = v₀
    · rw [if_pos ⟨h1, hNv⟩, if_pos h1]
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
  unfold PhiG pesoH PsiG
  rw [if_pos hdist, dif_pos hc, mul_one]
  beta_reduce
  rw [hini, hfim, Finset.prod_congr rfl (fun e _ => hT e)]
  by_cases h1 : (f 0).1.1 = v₀
  · by_cases h2 : (f (Fin.last N)).1.1 = v₀
    · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2]
      push_cast
      ring
    · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2]
      push_cast
      ring
  · rw [if_neg h1, if_neg h1]
    push_cast
    ring

/-! ## 3. A bijeção para um peso de nascimento qualquer -/

/-- O estado de passeio (sem divisibilidade) de um estado com memória. -/
def walkL {Dd : ℝ} {B : ℕ} (σ : O.SM Dd B) : O.estadosL Dd :=
  ⟨(σ.1.1, σ.1.2.1), mem_estadosL.mpr ⟨SM_condEst σ, (mem_SM σ).1⟩⟩

open Classical in
theorem ini_neG {bw : ℕ → ℕ × ℕ → ℝ} {v₀ : ℕ × ℕ} {σ : O.EstM} (h : O.ini bw v₀ σ ≠ 0) :
    σ.1 = v₀ ∧ σ.2.2 = ∅ := by
  unfold ini at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

theorem phi_partesG {bw : ℕ → ℕ × ℕ → ℝ} {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ}
    {F : Fin (N + 1) → O.SM Dd B} {G : Fin N → O.Escolha} (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) ∧
    O.ini bw v₀ (F 0).1 ≠ 0 ∧
    (∀ e : Fin N, O.transM bw Dd (F e.castSucc).1 (G e) (F e.succ).1 ≠ 0) ∧
    O.fim v₀ (F (Fin.last N)).1 ≠ 0 := by
  unfold PhiG pesoH at h
  by_cases hd : distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G)
  · rw [if_pos hd, mul_one] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    refine ⟨hd, fun h0 => h3 ?_, fun e he => h4 ?_, fun h0 => h2 ?_⟩
    · show ((O.ini bw v₀ (F 0).1 : ℝ) : ℂ) = 0
      rw [h0]; simp
    · exact Finset.prod_eq_zero (Finset.mem_univ e) he
    · show ((O.fim v₀ (F (Fin.last N)).1 : ℝ) : ℂ) = 0
      rw [h0]; simp
  · rw [if_neg hd, mul_zero] at h; exact absurd rfl h

section histGeral
variable {bw : ℕ → ℕ × ℕ → ℝ} {Dd : ℝ} {B N : ℕ} {v₀ : ℕ × ℕ} {F : Fin (N + 1) → O.SM Dd B}
  {G : Fin N → O.Escolha}

theorem compat_phiG (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 :=
  fun e => (transM_ne ((phi_partesG h).2.2.1 e)).1.1

theorem mem0_phiG (h : O.PhiG bw Dd B N v₀ F G ≠ 0) : (F 0).1.2.2 = ∅ :=
  (ini_neG (phi_partesG h).2.1).2

theorem memNova_phiG (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    ∀ e : Fin N, (F e.succ).1.2.2 = O.memNova (F e.castSucc).1.2.2 (G e)
      (F e.castSucc).1.1 (F e.castSucc).1.2.1 (F e.succ).1.2.1 :=
  fun e => (transM_ne ((phi_partesG h).2.2.1 e)).1.2.2.2.2.1

theorem Sh_canonG (HS : O.HipSup) (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    Sh G = (O.passeioH F G (compat_phiG h)).Scan := by
  have hm := memH F G (compat_phiG h) (mem0_phiG h) (memNova_phiG h)
  have hN : (O.passeioH F G (compat_phiG h)).memG (Sh G) (O.passeioH F G (compat_phiG h)).N = ∅ := by
    show (O.passeioH F G (compat_phiG h)).memG (Sh G) N = ∅
    rw [← hm N le_rfl]
    exact (fim_ne (phi_partesG h).2.2.2).2
  have hd : (O.passeioH F G (compat_phiG h)).distAbs (Sh G) :=
    distAbs_de_distintos F G (compat_phiG h) (mem0_phiG h) (memNova_phiG h) (phi_partesG h).1
  funext k
  by_cases hk : k < N
  · exact (O.passeioH F G (compat_phiG h)).S_eq_Scan HS (Sh G) hN hd hk
  · unfold Sh; rw [dif_neg hk]
    symm
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨k', h1, h2, _⟩ := ((O.passeioH F G (compat_phiG h)).mem_Scan k i).mp hi
    exact hk (by have : (O.passeioH F G (compat_phiG h)).N = N := rfl; omega)

/-- **Uma história de peso não nulo é a história canônica do seu passeio.** -/
theorem hist_eq_can (HS : O.HipSup) (hB : N * O.J.card ≤ B) (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    F = histF HS hB (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h) ∧
    G = histG (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h) := by
  set W' := passeioL (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h) with hW'
  have hWH : O.passeioH F G (compat_phiG h) = W' := by
    refine Passeio.ext' (W := O.passeioH F G (compat_phiG h)) (W' := W') rfl ?_ ?_ ?_
    · funext k; rfl
    · funext k; rfl
    · funext k; rfl
  have hS := Sh_canonG HS h
  have hm := memH F G (compat_phiG h) (mem0_phiG h) (memNova_phiG h)
  constructor
  · funext k
    apply Subtype.ext
    show (F k).1 = ((F k).1.1, (F k).1.2.1, W'.memG W'.Scan k.1)
    have := hm k.1 (by omega)
    rw [hS, hWH] at this
    exact Prod.ext rfl (Prod.ext rfl this)
  · funext e
    show G e = ((G e).1, W'.Scan e.1)
    refine Prod.ext rfl ?_
    show (G e).2 = W'.Scan e.1
    have := congrFun hS e.1
    unfold Sh at this
    rw [dif_pos e.2] at this
    rw [this, hWH]

end histGeral

theorem histF_congr (HS : O.HipSup) {Dd : ℝ} {B N : ℕ} (hB : N * O.J.card ≤ B)
    {f f' : Fin (N + 1) → O.estadosL Dd} {g g' : Fin N → (O.J → Fin (O.nA + 1))}
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2)
    (hc' : ∀ e : Fin N, compat (g' e) (f' e.castSucc).1.2 (f' e.succ).1.2)
    (h1 : f = f') (h2 : g = g') : histF HS hB f g hc = histF HS hB f' g' hc' := by
  subst h1 h2; rfl

theorem histG_congr {Dd : ℝ} {N : ℕ}
    {f f' : Fin (N + 1) → O.estadosL Dd} {g g' : Fin N → (O.J → Fin (O.nA + 1))}
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2)
    (hc' : ∀ e : Fin N, compat (g' e) (f' e.castSucc).1.2 (f' e.succ).1.2)
    (h1 : f = f') (h2 : g = g') : histG f g hc = histG f' g' hc' := by
  subst h1 h2; rfl

theorem phiG_eq (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {bw : ℕ → ℕ × ℕ → ℝ} {Dd : ℝ}
    {B N : ℕ} (hB : N * O.J.card ≤ B) {v₀ : ℕ × ℕ} {F : Fin (N + 1) → O.SM Dd B}
    {G : Fin N → O.Escolha} (h : O.PhiG bw Dd B N v₀ F G ≠ 0) :
    O.PhiG bw Dd B N v₀ F G = (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) *
      O.PsiG bw Dd N v₀ (fun e => walkL (F e)) (fun e => (G e).1) := by
  have hcan := phiG_can HS hV bw hB v₀ (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h)
  obtain ⟨hF, hG⟩ := hist_eq_can HS hB h
  have e1 : O.PhiG bw Dd B N v₀ F G = O.PhiG bw Dd B N v₀
      (histF HS hB (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h))
      (histG (fun e => walkL (F e)) (fun e => (G e).1) (compat_phiG h)) :=
    congrArg₂ (O.PhiG bw Dd B N v₀) hF hG
  rw [e1, hcan]

/-- **O momento com memória e peso de nascimento `bw` é κ vezes a soma dos passeios** (sem a
divisibilidade), com o peso `PsiG bw` (Lichtman §11: guardar ⟺ o primo volta). -/
theorem momento_geral_eq (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (bw : ℕ → ℕ × ℕ → ℝ)
    {Dd : ℝ} {B N : ℕ} (hB : N * O.J.card ≤ B) (v₀ : ℕ × ℕ) :
    O.momento bw Dd B N v₀ = (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) *
      ∑ f : Fin (N + 1) → O.estadosL Dd, ∑ g : Fin N → (O.J → Fin (O.nA + 1)),
        O.PsiG bw Dd N v₀ f g := by
  have hmom : O.momento bw Dd B N v₀ =
      ∑ F : Fin (N + 1) → O.SM Dd B, ∑ G : Fin N → O.Escolha, O.PhiG bw Dd B N v₀ F G := rfl
  rw [hmom, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun F G => O.PhiG bw Dd B N v₀ F G),
    ← Fintype.sum_prod_type'
      (f := fun f g => (((O.V ^ (O.nA + 1))⁻¹ : ℝ) : ℂ) * O.PsiG bw Dd N v₀ f g)]
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => ((fun e => walkL (x.1 e)), fun e => (x.2 e).1))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x _ hx y _ hy hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    obtain ⟨hF, hG⟩ := hist_eq_can HS hB hx
    obtain ⟨hF', hG'⟩ := hist_eq_can HS hB hy
    refine Prod.ext ?_ ?_
    · rw [hF, hF']
      exact histF_congr HS hB _ _ h1 h2
    · rw [hG, hG']
      exact histG_congr _ _ h1 h2
  · intro b _ hb
    have hψ : O.PsiG bw Dd N v₀ b.1 b.2 ≠ 0 := right_ne_zero_of_mul hb
    have hc : ∀ e : Fin N, compat (b.2 e) (b.1 e.castSucc).1.2 (b.1 e.succ).1.2 := by
      by_contra hn; apply hψ; unfold PsiG; rw [dif_neg hn]
    refine ⟨(histF HS hB b.1 b.2 hc, histG b.1 b.2 hc), Finset.mem_univ _, ?_, ?_⟩
    · show O.PhiG bw Dd B N v₀ (histF HS hB b.1 b.2 hc) (histG b.1 b.2 hc) ≠ 0
      rw [phiG_can HS hV bw hB v₀ b.1 b.2 hc]
      exact hb
    · apply Prod.ext
      · funext e; apply Subtype.ext; rfl
      · rfl
  · intro x _ hx
    exact phiG_eq HS hV hB hx

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.ini_geral
#print axioms H1Lichtman.DadosOp.transM_KwL
#print axioms H1Lichtman.DadosOp.phiG_can
#print axioms H1Lichtman.DadosOp.momento_geral_eq
