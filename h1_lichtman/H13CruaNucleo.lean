/-
# O núcleo da contagem da parte crua das arestas ligadas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Lichtman (11.13): na parte crua das arestas ligadas, a
  média sobre as posições `l` dá o fator (nA+1)^{−k}: para `T_f` bom (teste 2), no máximo dois valores
  `U = d_l·Z·T_f` têm `2Uρ` na janela de comprimento `16/p`, e `U` determina `(l, a)`.

DEFINIÇÕES
  aExt a j = a_j (1 fora de J);  tfv I a = (a_j)_{j ∈ J∖I};  Zv I a = ∏_{j ∈ I∖{i*}} a_j;  Tv I a = ∏ tfv I a,
  com i* = max I (= I.sup id).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `aProd_decomp` : ∏a = a_{i*}·Zv I a·Tv I a.
  * `afam_unica`, `pos_unica` : ∏a determina a; d_l = ∏(dPos t l) determina l.
  * `cop_aProd_prodTup` : a fora da tupla t ⟹ ∏a e ∏t coprimos.
  * `conta_ruim` : #{(a, l) admissíveis : T_f(a) = T, a_j ∈ Q para j ∈ I} ≤ |Q|^{|I|}·(nA+1)^k.
  * `conta_boa` : se T não é ruim e cada (a, l) admissível tem ∏a coprimo com ∏t e 2Uρ em
    [θ(p) − 16/p, θ(p)] módulo 1 (p = a_{i*}), então o mesmo número é ≤ 2|Q|.
  * `nucleo_cru` : Σ_a Σ_l [adm]·[a_I ⊆ Q]·peso(T_f(a)) ≤ 2|Q| + |Q|^{|I|}(nA+1)^k·e^{−λ_{i*}/4}.

HIPÓTESES (não provadas aqui)
  * `HipSup`, V_i > 0, t ∈ Tup, teste 2 para (t, r), I ⊆ J não vazio, e a hipótese própria `hadm`
    (coprimalidade e fase para cada (a, l) admissível; nas aplicações ela sai de `fase_alvo`).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (9.16) (teste 2) e (11.12)–(11.13).
-/
import H13Fase
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-- A família estendida a ℕ (1 fora de `J`). -/
def aExt {J : Finset ℕ} (a : J → ℕ) (j : ℕ) : ℕ := if h : j ∈ J then a ⟨j, h⟩ else 1

theorem aExt_val {J : Finset ℕ} (a : J → ℕ) (j : J) : aExt a j.1 = a j := by
  unfold aExt; rw [dif_pos j.2]

theorem aProd_eq_ext {J : Finset ℕ} (a : J → ℕ) : aProd a = ∏ j ∈ J, aExt a j := by
  unfold aProd
  rw [← Finset.prod_coe_sort J (fun j => aExt a j)]
  exact Finset.prod_congr rfl (fun j _ => (aExt_val a j).symm)

theorem sup_mem_of_nonempty {I : Finset ℕ} (hI : I.Nonempty) : I.sup id ∈ I := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup I hI id
  rw [he]; exact hi

namespace DadosOp

section defs
variable (O : DadosOp)

/-- `T_f` de `a` para `I`: as entradas fora de `I`. -/
def tfv (I : Finset ℕ) (a : O.J → ℕ) : (O.J \ I : Finset ℕ) → ℕ := fun i => aExt a i.1

/-- `Z` de `a` para `I`: o produto das entradas em `I ∖ {i*}`. -/
def Zv (I : Finset ℕ) (a : O.J → ℕ) : ℕ := ∏ i : (I.erase (I.sup id) : Finset ℕ), aExt a i.1

/-- O produto de `T_f`. -/
def Tv (I : Finset ℕ) (a : O.J → ℕ) : ℕ := ∏ i : (O.J \ I : Finset ℕ), O.tfv I a i

end defs

variable {O : DadosOp}

theorem aProd_decomp {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) (a : O.J → ℕ) :
    aProd a = aExt a (I.sup id) * O.Zv I a * O.Tv I a := by
  have hist := sup_mem_of_nonempty hI
  rw [aProd_eq_ext]
  unfold Zv Tv tfv
  rw [Finset.prod_coe_sort (I.erase (I.sup id)) (fun i => aExt a i),
    Finset.prod_coe_sort (O.J \ I) (fun i => aExt a i),
    ← Finset.prod_sdiff hIJ, ← Finset.mul_prod_erase I (fun i => aExt a i) hist]
  ring

theorem tfv_mem_escT {I : Finset ℕ} {a : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J) :
    O.tfv I a ∈ O.escT I := by
  unfold escT tfv
  rw [Fintype.mem_piFinset]
  intro i
  have hiJ : i.1 ∈ O.J := (Finset.mem_sdiff.mp i.2).1
  rw [show aExt a i.1 = a ⟨i.1, hiJ⟩ from aExt_val a ⟨i.1, hiJ⟩]
  exact mem_Afam.mp ha ⟨i.1, hiJ⟩

theorem Zv_mem_prodsZ {I : Finset ℕ} (hIJ : I ⊆ O.J) {a : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J) :
    O.Zv I a ∈ O.prodsZ I (I.sup id) := by
  unfold prodsZ Zv
  refine Finset.mem_image.mpr ⟨fun i => aExt a i.1, ?_, rfl⟩
  rw [Fintype.mem_piFinset]
  intro i
  have hiJ : i.1 ∈ O.J := hIJ (Finset.mem_of_mem_erase i.2)
  rw [show aExt a i.1 = a ⟨i.1, hiJ⟩ from aExt_val a ⟨i.1, hiJ⟩]
  exact mem_Afam.mp ha ⟨i.1, hiJ⟩

theorem afam_unica (HS : O.HipSup) {a a' : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J)
    (ha' : a' ∈ Afam O.α O.x O.J) (h : aProd a = aProd a') : a = a' := by
  funext i
  apply igual_de_dvd_aProd HS ha' (mem_Afam.mp ha i)
  rw [← h]
  exact Finset.dvd_prod_of_mem a (Finset.mem_univ i)

theorem pos_unica (HS : O.HipSup) {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    {l l' : O.J → Fin (O.nA + 1)} (h : prodTup (dPos t l) = prodTup (dPos t l')) : l = l' := by
  have h1 := prodTup_split t l
  have h2 := prodTup_split t l'
  have hd0 : 0 < prodTup (dPos t l) := prodTup_pos (dPos_mem_Tup ht l)
  have hb : aProd (bPos t l) = aProd (bPos t l') := by
    apply Nat.eq_of_mul_eq_mul_right hd0
    rw [← h1, h]
    exact h2
  have hbb := afam_unica HS (bPos_mem_Afam ht l) (bPos_mem_Afam ht l') hb
  funext i
  exact (mem_Tup.mp ht i).2 (congrFun hbb i)

theorem cop_aProd_prodTup (HS : O.HipSup) {a : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J)
    {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) (hne : ∀ i j, a i ≠ t i j) :
    Nat.Coprime (aProd a) (prodTup t) := by
  unfold aProd prodTup
  rw [Nat.coprime_prod_left_iff]
  intro i _
  rw [Nat.coprime_prod_right_iff]
  intro i' _
  rw [Nat.coprime_prod_right_iff]
  intro j _
  have hp := prime_of_mem_Pint (mem_Afam.mp ha i)
  have hq := prime_of_mem_Pint ((mem_Tup.mp ht i').1 j)
  rw [Nat.coprime_primes hp hq]
  by_cases hii : i = i'
  · subst hii; exact hne i j
  · intro he
    have hdisj := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2)
      (fun h => hii (Subtype.ext h))
    have h2 : a i ∈ Pint O.α O.x i' := by rw [he]; exact (mem_Tup.mp ht i').1 j
    exact Finset.disjoint_left.mp hdisj (mem_Afam.mp ha i) h2

open Classical in
/-- **Contagem com `T_f` ruim**: as entradas em `I` estão em `Q`, as de fora são `T_f`. -/
theorem conta_ruim {I : Finset ℕ} (Q : Finset ℕ) (T : (O.J \ I : Finset ℕ) → ℕ)
    (adm : (O.J → Fin (O.nA + 1)) → (O.J → ℕ) → Prop) :
    (((Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1)))).filter
      (fun x => O.tfv I x.1 = T)).filter (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q)).card
      ≤ Q.card ^ I.card * (O.nA + 1) ^ O.J.card := by
  set F := ((Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1)))).filter
      (fun x => O.tfv I x.1 = T)).filter (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q) with hF
  have hmaps : ∀ x ∈ F, ((fun i : I => aExt x.1 i.1), x.2) ∈
      Fintype.piFinset (fun _ : I => Q) ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1))) := by
    intro x hx
    rw [hF, Finset.mem_filter, Finset.mem_filter] at hx
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
    rw [Fintype.mem_piFinset]
    intro i
    exact hx.2.2 i.1 i.2
  have hinj : Set.InjOn (fun x : (O.J → ℕ) × (O.J → Fin (O.nA + 1)) =>
      ((fun i : I => aExt x.1 i.1), x.2)) F := by
    intro x hx x' hx' hxx
    rw [Finset.mem_coe, hF, Finset.mem_filter, Finset.mem_filter] at hx hx'
    simp only [Prod.mk.injEq] at hxx
    obtain ⟨h1, h2⟩ := hxx
    refine Prod.ext ?_ h2
    funext j
    rw [← aExt_val x.1 j, ← aExt_val x'.1 j]
    by_cases hj : j.1 ∈ I
    · exact congrFun h1 ⟨j.1, hj⟩
    · have hjs : j.1 ∈ O.J \ I := Finset.mem_sdiff.mpr ⟨j.2, hj⟩
      have e1 := congrFun hx.1.2 ⟨j.1, hjs⟩
      have e2 := congrFun hx'.1.2 ⟨j.1, hjs⟩
      unfold tfv at e1 e2
      exact e1.trans e2.symm
  calc F.card ≤ (Fintype.piFinset (fun _ : I => Q) ×ˢ
        (Finset.univ : Finset (O.J → Fin (O.nA + 1)))).card :=
      Finset.card_le_card_of_injOn _ (fun x hx => hmaps x hx) hinj
    _ = Q.card ^ I.card * (O.nA + 1) ^ O.J.card := by
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Finset.card_univ]
      simp

open Classical in
/-- **Contagem com `T_f` bom**: no máximo `2|Q|` pares `(a, l)` (Lichtman (11.13)): fixado o primo
`p = a_{i*} ∈ Q`, os valores `U = d_l·Z·T_f` têm `2Uρ` num intervalo de comprimento `16/p` e são
separados pelo teste 2, logo há no máximo dois; e `U` determina `(l, a)`. -/
theorem conta_boa (HS : O.HipSup) {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1))
    {r : ℝ} (Q : Finset ℕ) {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) (θ : ℕ → ℝ)
    (adm : (O.J → Fin (O.nA + 1)) → (O.J → ℕ) → Prop)
    (hadm : ∀ l a, a ∈ Afam O.α O.x O.J → adm l a → (∀ i ∈ I, aExt a i ∈ Q) →
      Nat.Coprime (aProd a) (prodTup t) ∧
      ∃ m : ℤ, θ (aExt a (I.sup id)) - 16 / (aExt a (I.sup id) : ℝ) ≤
          2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * r - m ∧
        2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * r - m ≤ θ (aExt a (I.sup id)))
    (T : (O.J \ I : Finset ℕ) → ℕ) (hR : ¬ O.TfRuim I t r T) :
    (((Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1)))).filter
      (fun x => O.tfv I x.1 = T)).filter (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q)).card
      ≤ 2 * Q.card := by
  have hist : I.sup id ∈ I := sup_mem_of_nonempty hI
  have histJ : I.sup id ∈ O.J := hIJ hist
  set F := ((Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1)))).filter
      (fun x => O.tfv I x.1 = T)).filter (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q) with hF
  have hmem : ∀ x ∈ F, x.1 ∈ Afam O.α O.x O.J ∧ O.tfv I x.1 = T ∧ adm x.2 x.1 ∧
      ∀ i ∈ I, aExt x.1 i ∈ Q := by
    intro x hx
    rw [hF, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨hx.1.1.1, hx.1.2, hx.2.1, hx.2.2⟩
  have hTv : ∀ x ∈ F, O.Tv I x.1 = ∏ i, T i := by
    intro x hx
    unfold Tv; rw [(hmem x hx).2.1]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun x => aExt x.1 (I.sup id)) (t := Q)
    (fun x hx => (hmem x hx).2.2.2 (I.sup id) hist) 2 ?_
  intro p _
  show (F.filter (fun x => aExt x.1 (I.sup id) = p)).card ≤ 2
  set Fp := F.filter (fun x => aExt x.1 (I.sup id) = p) with hFp
  have hmemp : ∀ x ∈ Fp, x ∈ F ∧ aExt x.1 (I.sup id) = p := fun x hx => Finset.mem_filter.mp hx
  by_cases hne : Fp.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]; omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hpP : p ∈ Pint O.α O.x (I.sup id) := by
    obtain ⟨h1, h2⟩ := hmemp x₀ hx₀
    rw [← h2, show aExt x₀.1 (I.sup id) = x₀.1 ⟨I.sup id, histJ⟩ from
      aExt_val x₀.1 ⟨I.sup id, histJ⟩]
    exact mem_Afam.mp (hmem x₀ h1).1 ⟨I.sup id, histJ⟩
  obtain ⟨hpp, hpl, -⟩ := mem_Pint.mp hpP
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hsep0 : 2 * (16 / (p : ℝ)) ≤ 100 * Real.exp (-lam O.α O.x (I.sup id)) := by
    have hinv : 1 / (p : ℝ) < Real.exp (-lam O.α O.x (I.sup id)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) hpl
    have he0 := Real.exp_pos (-lam O.α O.x (I.sup id))
    have : 2 * (16 / (p : ℝ)) = 32 * (1 / (p : ℝ)) := by ring
    rw [this]; linarith
  set U : (O.J → ℕ) × (O.J → Fin (O.nA + 1)) → ℤ := fun x =>
    ((prodTup (dPos t x.2) * O.Zv I x.1 * O.Tv I x.1 : ℕ) : ℤ) with hU
  -- `U` determina `(a, l)`
  have hinj : Set.InjOn U Fp := by
    intro x hx x' hx' hxx
    rw [Finset.mem_coe] at hx hx'
    obtain ⟨hxF, hxp⟩ := hmemp x hx
    obtain ⟨hxF', hxp'⟩ := hmemp x' hx'
    obtain ⟨hA, _, hadx, hQx⟩ := hmem x hxF
    obtain ⟨hA', _, hadx', hQx'⟩ := hmem x' hxF'
    have hcop := (hadm x.2 x.1 hA hadx hQx).1
    have hcop' := (hadm x'.2 x'.1 hA' hadx' hQx').1
    have hN : prodTup (dPos t x.2) * O.Zv I x.1 * O.Tv I x.1 =
        prodTup (dPos t x'.2) * O.Zv I x'.1 * O.Tv I x'.1 := by
      simp only [hU] at hxx; exact_mod_cast hxx
    have hdec := aProd_decomp hIJ hI x.1
    have hdec' := aProd_decomp hIJ hI x'.1
    rw [hxp] at hdec
    rw [hxp'] at hdec'
    have hmul : prodTup (dPos t x.2) * aProd x.1 = prodTup (dPos t x'.2) * aProd x'.1 := by
      calc prodTup (dPos t x.2) * aProd x.1
          = p * (prodTup (dPos t x.2) * O.Zv I x.1 * O.Tv I x.1) := by rw [hdec]; ring
        _ = p * (prodTup (dPos t x'.2) * O.Zv I x'.1 * O.Tv I x'.1) := by rw [hN]
        _ = prodTup (dPos t x'.2) * aProd x'.1 := by rw [hdec']; ring
    have hdv : prodTup (dPos t x.2) ∣ prodTup t := by
      rw [prodTup_split t x.2]; exact Dvd.intro_left _ rfl
    have hdv' : prodTup (dPos t x'.2) ∣ prodTup t := by
      rw [prodTup_split t x'.2]; exact Dvd.intro_left _ rfl
    have hg1 : Nat.gcd (prodTup (dPos t x.2) * aProd x.1) (prodTup t) = prodTup (dPos t x.2) := by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hcop, Nat.gcd_eq_left hdv]
    have hg2 : Nat.gcd (prodTup (dPos t x'.2) * aProd x'.1) (prodTup t) =
        prodTup (dPos t x'.2) := by
      rw [Nat.Coprime.gcd_mul_right_cancel _ hcop', Nat.gcd_eq_left hdv']
    have hdd : prodTup (dPos t x.2) = prodTup (dPos t x'.2) := by
      rw [← hg1, ← hg2, hmul]
    have hll := pos_unica HS ht hdd
    have hd0 : 0 < prodTup (dPos t x.2) := prodTup_pos (dPos_mem_Tup ht x.2)
    have haa : aProd x.1 = aProd x'.1 := by
      apply Nat.eq_of_mul_eq_mul_left hd0
      rw [hmul, hdd]
    exact Prod.ext (afam_unica HS hA hA' haa) hll
  rw [← Finset.card_image_of_injOn hinj]
  apply no_maximo_dois (r := r) (θ := θ p - 16 / p) (ε := 16 / p) (by positivity) (Fp.image U)
  · intro U₁ hU₁ U₂ hU₂ hne k
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU₁
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hU₂
    obtain ⟨hxF, -⟩ := hmemp x hx
    obtain ⟨hxF', -⟩ := hmemp x' hx'
    have hA := (hmem x hxF).1
    have hA' := (hmem x' hxF').1
    have hT1 := hTv x hxF
    have hT2 := hTv x' hxF'
    have hZne : prodTup (dPos t x.2) * O.Zv I x.1 ≠ prodTup (dPos t x'.2) * O.Zv I x'.1 := by
      intro he
      apply hne
      simp only [hU]
      rw [hT1, hT2, he]
    have hexpr : ((U x - U x' : ℤ) : ℝ) * r =
        ((((prodTup (dPos t x.2) * O.Zv I x.1 : ℕ) : ℝ) -
          ((prodTup (dPos t x'.2) * O.Zv I x'.1 : ℕ) : ℝ)) * ((∏ i, T i : ℕ) : ℝ) * r) := by
      simp only [hU]
      rw [hT1, hT2]
      push_cast
      ring
    rw [hexpr]
    by_contra hlt
    push Not at hlt
    apply hR
    refine ⟨x.2, x'.2, O.Zv I x.1, Zv_mem_prodsZ hIJ hA, O.Zv I x'.1, Zv_mem_prodsZ hIJ hA',
      hZne, k, ?_⟩
    linarith
  · intro U₁ hU₁
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU₁
    obtain ⟨hxF, hxp⟩ := hmemp x hx
    obtain ⟨hA, _, hadx, hQx⟩ := hmem x hxF
    obtain ⟨-, m, h1, h2⟩ := hadm x.2 x.1 hA hadx hQx
    rw [hxp] at h1 h2
    refine ⟨m, ?_, ?_⟩
    · simp only [hU, Int.cast_natCast]; linarith
    · simp only [hU, Int.cast_natCast]; linarith

open Classical in
/-- **O núcleo da contagem crua** (Lichtman (11.13)): soma, sobre as famílias `a` que chegam e as
posições `l`, do peso de `T_f` nas transições admissíveis com as entradas de `I` em `Q`. -/
theorem nucleo_cru (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i)
    {t : O.J → Fin (O.nA + 1) → ℕ} (ht : t ∈ O.Tup (O.nA + 1)) {r : ℝ} (h2 : O.teste2 t r)
    (Q : Finset ℕ) {I : Finset ℕ} (hIJ : I ⊆ O.J) (hI : I.Nonempty) (θ : ℕ → ℝ)
    (adm : (O.J → Fin (O.nA + 1)) → (O.J → ℕ) → Prop)
    (hadm : ∀ l a, a ∈ Afam O.α O.x O.J → adm l a → (∀ i ∈ I, aExt a i ∈ Q) →
      Nat.Coprime (aProd a) (prodTup t) ∧
      ∃ m : ℤ, θ (aExt a (I.sup id)) - 16 / (aExt a (I.sup id) : ℝ) ≤
          2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * r - m ∧
        2 * ((prodTup (dPos t l) * O.Zv I a * O.Tv I a : ℕ) : ℝ) * r - m ≤ θ (aExt a (I.sup id))) :
    ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
      (if adm l a ∧ ∀ i ∈ I, aExt a i ∈ Q then O.pesoTf I (O.tfv I a) else 0)
    ≤ 2 * Q.card + ((Q.card ^ I.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) *
        Real.exp (-lam O.α O.x (I.sup id) / 4) := by
  set s := Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1))) with hs
  set g : (O.J → ℕ) × (O.J → Fin (O.nA + 1)) → ℝ := fun x =>
    if adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q then O.pesoTf I (O.tfv I x.1) else 0 with hg
  have e1 : ∑ a ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
      (if adm l a ∧ ∀ i ∈ I, aExt a i ∈ Q then O.pesoTf I (O.tfv I a) else 0) = ∑ x ∈ s, g x := by
    rw [hs, Finset.sum_product]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := fun x => O.tfv I x.1) (t := O.escT I)
    (fun x hx => tfv_mem_escT (Finset.mem_product.mp hx).1)]
  set C : ℝ := ((Q.card ^ I.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) with hC
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hfib : ∀ T ∈ O.escT I, ∑ x ∈ s with O.tfv I x.1 = T, g x ≤
      O.pesoTf I T * (2 * Q.card) + (if O.TfRuim I t r T then O.pesoTf I T else 0) * C := by
    intro T _
    have hw0 := pesoTf_nonneg hV I T
    have e2 : ∑ x ∈ s with O.tfv I x.1 = T, g x =
        (((s.filter (fun x => O.tfv I x.1 = T)).filter
          (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q)).card : ℝ) * O.pesoTf I T := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter,
        Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [hg]
      by_cases hT : O.tfv I x.1 = T
      · rw [if_pos hT, if_pos hT, hT]
        split_ifs <;> simp
      · rw [if_neg hT, if_neg hT]
    rw [e2]
    by_cases hR : O.TfRuim I t r T
    · rw [if_pos hR]
      have hc := conta_ruim (O := O) Q T adm
      have hc' : (((s.filter (fun x => O.tfv I x.1 = T)).filter
          (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q)).card : ℝ) ≤ C := by
        rw [hC]; exact_mod_cast hc
      have : 0 ≤ O.pesoTf I T * (2 * Q.card) := by positivity
      nlinarith
    · rw [if_neg hR, zero_mul, add_zero]
      have hc := conta_boa HS ht Q hIJ hI θ adm hadm T hR
      have hc' : (((s.filter (fun x => O.tfv I x.1 = T)).filter
          (fun x => adm x.2 x.1 ∧ ∀ i ∈ I, aExt x.1 i ∈ Q)).card : ℝ) ≤ 2 * Q.card := by
        exact_mod_cast hc
      nlinarith
  calc ∑ T ∈ O.escT I, ∑ x ∈ s with O.tfv I x.1 = T, g x
      ≤ ∑ T ∈ O.escT I, (O.pesoTf I T * (2 * Q.card) +
        (if O.TfRuim I t r T then O.pesoTf I T else 0) * C) := Finset.sum_le_sum hfib
    _ = (∑ T ∈ O.escT I, O.pesoTf I T) * (2 * Q.card) +
        (∑ T ∈ O.escT I, (if O.TfRuim I t r T then O.pesoTf I T else 0)) * C := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    _ ≤ 1 * (2 * Q.card) + Real.exp (-lam O.α O.x (I.sup id) / 4) * C := by
        rw [soma_pesoTf hV I]
        have := h2 I (Finset.mem_powerset.mpr hIJ) hI
        nlinarith
    _ = _ := by ring

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.conta_boa
#print axioms H1Lichtman.DadosOp.nucleo_cru
