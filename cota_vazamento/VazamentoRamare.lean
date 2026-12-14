/-
# Intervalos de primos médios, padrões e a identidade de Ramaré para o vazamento   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Este arquivo faz, para o vazamento gV h, o passo (6.4)–(6.5) de Lichtman (arXiv 2611.28392,
  Lema 6.1), que lá é feito para μ.

DEFINIÇÕES (escala x, expoente α)
  lam α x j  = 2^{j−1}·(ln x)^α ;   Pint α x j = primos em (e^{λ_j}, e^{2λ_j}]  (seção 4 de Lichtman).
  om α x j N = número de primos de Pint j que dividem N ;  uu α x j N = 1 se om ≥ 1, senão 0.
  Afam α x J = escolhas f de um primo f(j) ∈ Pint j para cada j ∈ J ;  aProd f = ∏_j f(j).
  padrao B H N = ∏_{j∈H} u_j(N) · ∏_{j ∈ [1,B]∖H} (1 − u_j(N))   (o conjunto exato de intervalos
                 atingidos por N é H).
  tipico k H : alguma classe de índices mod 3 tem ≥ k elementos de H.
  ativo k H  : k índices de H numa mesma classe mod 3 (portanto com saltos ≥ 3).
  passivo B k H N : o fator de padrao fora dos intervalos ativos.
  somaRamare h J φ v = Σ_{f, aProd f | v} cR(v / aProd f),
      cR(q) = gV h q · φ(q) / ∏_{j∈J} (ω_j(q) + 1).

O QUE ESTÁ PROVADO (sem hipótese; x ≥ 1, índices ≥ 1)
  * `Pint_disjoint` : os intervalos de índices distintos são disjuntos.
  * `card_Afam_dvd` : #{f : aProd f | v} = ∏_{j∈J} ω_j(v).
  * `ramare_bom`    : se h se anula a partir de Y, todo primo ativo é ≥ Y, φ não muda ao multiplicar
        por um primo ativo, e nenhum primo ativo divide v ao quadrado:
        gV h v · ∏_{j∈J} u_j(v) · φ(v) = (−1)^{|J|} · somaRamare h J φ v.      (Lichtman (6.5))
  * `ramare_cota`   : se |h| ≤ H e |φ| ≤ 1: |somaRamare h J φ v| ≤ H·#{k | v : k < Y}.
        (Lichtman (6.4) com a cota trivial do vazamento.)
  * `soma_padroes`  : Σ_{H ⊆ [1,B]} padrao B H N = 1.
  * `ativo_spec`, `padrao_eq`, `passivo_mul`, `passivo_abs_le` : a decomposição ativo/passivo
        de Lichtman (4.4).
-/
import VazamentoBase
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius

/-! ## 1. Intervalos -/

/-- `λ_j = 2^{j−1}·(ln x)^α`. -/
noncomputable def lam (α x : ℝ) (j : ℕ) : ℝ := 2 ^ (j - 1) * (Real.log x) ^ α

/-- `P_j` = primos em `(e^{λ_j}, e^{2λ_j}]`. -/
noncomputable def Pint (α x : ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (2 * lam α x j)⌋₊).filter
    (fun p => p.Prime ∧ Real.exp (lam α x j) < p)

/-- `ω_j(N)`: número de primos de `P_j` que dividem `N`. -/
noncomputable def om (α x : ℝ) (j N : ℕ) : ℕ := ((Pint α x j).filter (· ∣ N)).card

/-- `u_j(N) = 1` se algum primo de `P_j` divide `N`. -/
noncomputable def uu (α x : ℝ) (j N : ℕ) : ℝ := if om α x j N = 0 then 0 else 1

variable {α x : ℝ}

theorem mem_Pint {j p : ℕ} :
    p ∈ Pint α x j ↔
      p.Prime ∧ Real.exp (lam α x j) < p ∧ (p : ℝ) ≤ Real.exp (2 * lam α x j) := by
  unfold Pint
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨h3, h4, h2⟩
  · rintro ⟨h3, h4, h2⟩; exact ⟨⟨h3.one_lt.le, h2⟩, h3, h4⟩

theorem lam_dobra (hx : 1 ≤ x) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    2 * lam α x i ≤ lam α x j := by
  unfold lam
  have hL : 0 ≤ (Real.log x) ^ α := Real.rpow_nonneg (Real.log_nonneg hx) α
  have h2 : (2 : ℝ) * 2 ^ (i - 1) ≤ 2 ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

theorem Pint_disjoint (hx : 1 ≤ x) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    Disjoint (Pint α x i) (Pint α x j) := by
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 := (mem_Pint.mp hpi).2.2
    have h2 := (mem_Pint.mp hpj).2.1
    have h3 := Real.exp_le_exp.mpr (lam_dobra (α := α) hx hi h)
    linarith
  · have h1 := (mem_Pint.mp hpj).2.2
    have h2 := (mem_Pint.mp hpi).2.1
    have h3 := Real.exp_le_exp.mpr (lam_dobra (α := α) hx hj h)
    linarith

theorem prime_of_mem_Pint {j p : ℕ} (h : p ∈ Pint α x j) : p.Prime := (mem_Pint.mp h).1

/-! ## 2. Contagem de primos de um intervalo -/

theorem om_mul_fora {j p : ℕ} (hp : p.Prime) (hpj : p ∉ Pint α x j) (w : ℕ) :
    om α x j (p * w) = om α x j w := by
  unfold om
  congr 1
  refine Finset.filter_congr fun q hq => ?_
  have hq' := prime_of_mem_Pint hq
  constructor
  · intro hd
    rcases (Nat.Prime.dvd_mul hq').mp hd with h1 | h1
    · have : q = p := (Nat.prime_dvd_prime_iff_eq hq' hp).mp h1
      exact absurd (this ▸ hq) hpj
    · exact h1
  · intro hd; exact Dvd.dvd.mul_left hd p

theorem om_mul_dentro {j p : ℕ} (hpj : p ∈ Pint α x j) {w : ℕ} (hpw : ¬ p ∣ w) :
    om α x j (p * w) = om α x j w + 1 := by
  unfold om
  have hp := prime_of_mem_Pint hpj
  have e : (Pint α x j).filter (· ∣ p * w) = insert p ((Pint α x j).filter (· ∣ w)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hd⟩
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        refine ⟨hq, ?_⟩
        rcases (Nat.Prime.dvd_mul (prime_of_mem_Pint hq)).mp hd with h1 | h1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq (prime_of_mem_Pint hq) hp).mp h1) hqp
        · exact h1
    · rintro (h | ⟨hq, hd⟩)
      · exact ⟨h ▸ hpj, h ▸ dvd_mul_right p w⟩
      · exact ⟨hq, Dvd.dvd.mul_left hd p⟩
  rw [e, Finset.card_insert_of_notMem]
  simp [hpw]

theorem om_prod_fora {j : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∉ Pint α x j) (w : ℕ) :
    om α x j ((∏ p ∈ S, p) * w) = om α x j w := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS, mul_assoc,
      om_mul_fora (hS p (Finset.mem_insert_self p S)).1 (hS p (Finset.mem_insert_self p S)).2,
      ih fun q hq => hS q (Finset.mem_insert_of_mem hq)]

theorem uu_def_one {j N : ℕ} (h : om α x j N ≠ 0) : uu α x j N = 1 := by
  unfold uu; rw [ite_eq_right h]

theorem uu_def_zero {j N : ℕ} (h : om α x j N = 0) : uu α x j N = 0 := by
  unfold uu; rw [ite_eq_left h]

theorem uu_nonneg (j N : ℕ) : 0 ≤ uu α x j N := by
  unfold uu; split_ifs <;> norm_num

theorem uu_le_one (j N : ℕ) : uu α x j N ≤ 1 := by
  unfold uu; split_ifs <;> norm_num

/-! ## 3. A família ativa -/

/-- Escolhas de um primo em cada intervalo ativo. -/
noncomputable def Afam (α x : ℝ) (J : Finset ℕ) : Finset (J → ℕ) :=
  Fintype.piFinset (fun j : J => Pint α x j)

/-- O produto dos primos escolhidos. -/
def aProd {J : Finset ℕ} (f : J → ℕ) : ℕ := ∏ j : J, f j

theorem mem_Afam {J : Finset ℕ} {f : J → ℕ} : f ∈ Afam α x J ↔ ∀ j : J, f j ∈ Pint α x j := by
  unfold Afam; rw [Fintype.mem_piFinset]

theorem Afam_inj (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have hne' : (i : ℕ) ≠ j := fun h => hne (Subtype.ext h)
  have hd := Pint_disjoint hx (hJ1 i i.2) (hJ1 j j.2) hne' (α := α)
  have hi := mem_Afam.mp hf i
  have hj := mem_Afam.mp hf j
  rw [hij] at hi
  exact Finset.disjoint_left.mp hd hi hj

theorem aProd_eq (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) : aProd f = ∏ p ∈ Finset.univ.image f, p := by
  unfold aProd
  rw [Finset.prod_image (fun i _ j _ h => Afam_inj hx hJ1 hf h)]

theorem card_image_Afam (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) : (Finset.univ.image f).card = J.card := by
  rw [Finset.card_image_of_injective _ (Afam_inj hx hJ1 hf), Finset.card_univ,
    Fintype.card_coe]

theorem mem_image_Afam {J : Finset ℕ} {f : J → ℕ} (hf : f ∈ Afam α x J) {p : ℕ}
    (hp : p ∈ Finset.univ.image f) : ∃ j : J, p = f j ∧ p ∈ Pint α x j := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
  exact ⟨j, hj.symm, hj ▸ mem_Afam.mp hf j⟩

theorem aProd_dvd_iff (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) (v : ℕ) : aProd f ∣ v ↔ ∀ j : J, f j ∣ v := by
  constructor
  · intro h j
    exact (Finset.dvd_prod_of_mem f (Finset.mem_univ j)).trans h
  · intro h
    rw [aProd_eq hx hJ1 hf]
    refine Finset.prod_primes_dvd v (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨j, rfl, hj⟩ := mem_image_Afam hf hp
      exact (prime_of_mem_Pint hj).prime
    · obtain ⟨j, rfl, _⟩ := mem_image_Afam hf hp
      exact h j

theorem card_Afam_dvd (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (v : ℕ) :
    ((Afam α x J).filter (fun f => aProd f ∣ v)).card = ∏ j ∈ J, om α x j v := by
  have e : (Afam α x J).filter (fun f => aProd f ∣ v)
      = Fintype.piFinset (fun j : J => (Pint α x j).filter (· ∣ v)) := by
    ext f
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hf, hd⟩ j
      exact Finset.mem_filter.mpr ⟨mem_Afam.mp hf j, (aProd_dvd_iff hx hJ1 hf v).mp hd j⟩
    · intro h
      have hf : f ∈ Afam α x J := mem_Afam.mpr fun j => (Finset.mem_filter.mp (h j)).1
      exact ⟨hf, (aProd_dvd_iff hx hJ1 hf v).mpr fun j => (Finset.mem_filter.mp (h j)).2⟩
  rw [e, Fintype.card_piFinset]
  exact Finset.prod_coe_sort J (fun j => om α x j v)

/-- Fora de `J`, dividir pelos primos escolhidos não muda `ω_i`. -/
theorem om_aProd_fora (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) {i : ℕ} (hi : 1 ≤ i) (hiJ : i ∉ J) (w : ℕ) :
    om α x i (aProd f * w) = om α x i w := by
  rw [aProd_eq hx hJ1 hf]
  refine om_prod_fora _ (fun p hp => ?_) w
  obtain ⟨j, rfl, hj⟩ := mem_image_Afam hf hp
  refine ⟨prime_of_mem_Pint hj, fun hpi => ?_⟩
  have hne : (j : ℕ) ≠ i := fun h => hiJ (h ▸ j.2)
  exact Finset.disjoint_left.mp (Pint_disjoint hx (hJ1 j j.2) hi hne) hj hpi

/-- Dentro de `J`, o primo escolhido conta uma vez. -/
theorem om_aProd_dentro (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) (j : J) {w : ℕ} (hw : ∀ i : J, ¬ f i ∣ w) :
    om α x j (aProd f * w) = om α x j w + 1 := by
  rw [aProd_eq hx hJ1 hf]
  have hmem : f j ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j)
  rw [← Finset.mul_prod_erase _ _ hmem, mul_assoc]
  have hfj := mem_Afam.mp hf j
  have hndvd : ¬ f j ∣ (∏ p ∈ (Finset.univ.image f).erase (f j), p) * w := by
    intro hd
    rcases (Nat.Prime.dvd_mul (prime_of_mem_Pint hfj)).mp hd with h1 | h1
    · obtain ⟨q, hq, hpq⟩ :=
        (Prime.dvd_finsetProd_iff (prime_of_mem_Pint hfj).prime _).mp h1
      obtain ⟨i, rfl, hi⟩ := mem_image_Afam hf (Finset.mem_of_mem_erase hq)
      have : f j = f i := (Nat.prime_dvd_prime_iff_eq (prime_of_mem_Pint hfj)
        (prime_of_mem_Pint hi)).mp hpq
      exact (Finset.ne_of_mem_erase hq) this.symm
    · exact hw j h1
  rw [om_mul_dentro hfj hndvd]
  congr 1
  refine om_prod_fora _ (fun p hp => ?_) w
  obtain ⟨i, rfl, hi⟩ := mem_image_Afam hf (Finset.mem_of_mem_erase hp)
  refine ⟨prime_of_mem_Pint hi, fun hpj => ?_⟩
  have hne : f i ≠ f j := Finset.ne_of_mem_erase hp
  have hij : i ≠ j := fun h => hne (h ▸ rfl)
  have hij' : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
  exact Finset.disjoint_left.mp (Pint_disjoint hx (hJ1 i i.2) (hJ1 j j.2) hij') hi hpj

/-- `(6.4)`: dividir por `aProd f` baixa `ω_j` em no máximo um. -/
theorem om_le_om_div (hx : 1 ≤ x) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) {f : J → ℕ}
    (hf : f ∈ Afam α x J) (j : J) {v : ℕ} (hd : aProd f ∣ v) :
    om α x j v ≤ om α x j (v / aProd f) + 1 := by
  set w := v / aProd f with hwdef
  have hv : v = aProd f * w := (Nat.mul_div_cancel' hd).symm
  unfold om
  have hsub : (Pint α x j).filter (· ∣ v) ⊆ insert (f j) ((Pint α x j).filter (· ∣ w)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_insert, Finset.mem_filter]
    have hqp := prime_of_mem_Pint hq.1
    rw [hv] at hq
    rcases (Nat.Prime.dvd_mul hqp).mp hq.2 with h1 | h1
    · left
      rw [aProd_eq hx hJ1 hf] at h1
      obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp h1
      obtain ⟨i, rfl, hi⟩ := mem_image_Afam hf hp
      have hq_eq : q = f i := (Nat.prime_dvd_prime_iff_eq hqp (prime_of_mem_Pint hi)).mp hqp'
      by_contra hne
      have hij : i ≠ j := fun h => hne (h ▸ hq_eq)
      have hij' : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
      exact Finset.disjoint_left.mp (Pint_disjoint hx (hJ1 i i.2) (hJ1 j j.2) hij')
        (hq_eq ▸ hi) hq.1
    · right; exact ⟨hq.1, h1⟩
  calc ((Pint α x j).filter (· ∣ v)).card
      ≤ (insert (f j) ((Pint α x j).filter (· ∣ w))).card := Finset.card_le_card hsub
    _ ≤ ((Pint α x j).filter (· ∣ w)).card + 1 := Finset.card_insert_le _ _

/-! ## 4. A identidade de Ramaré para o vazamento -/

/-- `c(q) = gV h q · φ(q) / ∏_{j∈J} (ω_j(q) + 1)`. -/
noncomputable def cR (α x : ℝ) (h : ℕ → ℝ) (J : Finset ℕ) (phiM : ℕ → ℝ) (q : ℕ) : ℝ :=
  gV h q * phiM q / ∏ j ∈ J, ((om α x j q : ℝ) + 1)

/-- `Σ_{f, aProd f | v} c(v / aProd f)`. -/
noncomputable def somaRamare (α x : ℝ) (h : ℕ → ℝ) (J : Finset ℕ) (phiM : ℕ → ℝ) (v : ℕ) : ℝ :=
  ∑ f ∈ Afam α x J, if aProd f ∣ v then cR α x h J phiM (v / aProd f) else 0

theorem prod_om_pos {J : Finset ℕ} : 0 < ∏ j ∈ J, ((om α x j 0 : ℝ) + 1) := by
  exact Finset.prod_pos fun j _ => by positivity

theorem den_pos (J : Finset ℕ) (q : ℕ) : 0 < ∏ j ∈ J, ((om α x j q : ℝ) + 1) :=
  Finset.prod_pos fun j _ => by positivity

theorem abs_cR_le (h : ℕ → ℝ) (J : Finset ℕ) {phiM : ℕ → ℝ} (hphi1 : ∀ N, |phiM N| ≤ 1)
    (q : ℕ) : |cR α x h J phiM q| ≤ |gV h q| := by
  unfold cR
  rw [abs_div, abs_mul, abs_of_pos (den_pos J q)]
  have h1 : 1 ≤ ∏ j ∈ J, ((om α x j q : ℝ) + 1) := by
    calc (1 : ℝ) = ∏ j ∈ J, (1 : ℝ) := by rw [Finset.prod_const_one]
      _ ≤ ∏ j ∈ J, ((om α x j q : ℝ) + 1) := by
          apply Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          intro j _
          have : (0 : ℝ) ≤ om α x j q := Nat.cast_nonneg _
          linarith
  rw [div_le_iff₀ (den_pos J q)]
  calc |gV h q| * |phiM q| ≤ |gV h q| * 1 := mul_le_mul_of_nonneg_left (hphi1 q) (abs_nonneg _)
    _ = |gV h q| * 1 := rfl
    _ ≤ |gV h q| * ∏ j ∈ J, ((om α x j q : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- O fator passivo não vê os primos ativos. -/
theorem phiM_aProd {J : Finset ℕ} (hx : 1 ≤ x) (hJ1 : ∀ j ∈ J, 1 ≤ j) {phiM : ℕ → ℝ}
    (hphi : ∀ j ∈ J, ∀ p ∈ Pint α x j, ∀ w, phiM (p * w) = phiM w) {f : J → ℕ}
    (hf : f ∈ Afam α x J) (w : ℕ) : phiM (aProd f * w) = phiM w := by
  rw [aProd_eq hx hJ1 hf]
  have key : ∀ S : Finset ℕ, S ⊆ Finset.univ.image f → phiM ((∏ p ∈ S, p) * w) = phiM w := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert p S hpS ih =>
      intro hsub
      rw [Finset.prod_insert hpS, mul_assoc]
      obtain ⟨j, hpj, hj⟩ := mem_image_Afam hf (hsub (Finset.mem_insert_self p S))
      rw [hphi j j.2 p hj]
      exact ih ((Finset.subset_insert p S).trans hsub)
  exact key _ le_rfl

/-- **Identidade de Ramaré (Lichtman (6.5)) para o vazamento.** -/
theorem ramare_bom (hx : 1 ≤ x) {h : ℕ → ℝ} {Y : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j) (hJY : ∀ j ∈ J, ∀ p ∈ Pint α x j, Y ≤ p)
    {phiM : ℕ → ℝ} (hphi : ∀ j ∈ J, ∀ p ∈ Pint α x j, ∀ w, phiM (p * w) = phiM w)
    {v : ℕ} (hv : v ≠ 0) (hsq : ∀ j ∈ J, ∀ p ∈ Pint α x j, ¬ p ^ 2 ∣ v) :
    gV h v * (∏ j ∈ J, uu α x j v) * phiM v = (-1) ^ J.card * somaRamare α x h J phiM v := by
  -- cada termo da soma de Ramaré é a mesma constante
  set C : ℝ := (-1) ^ J.card * gV h v * phiM v / ∏ j ∈ J, (om α x j v : ℝ) with hC
  have hterm : ∀ f ∈ (Afam α x J).filter (fun f => aProd f ∣ v),
      cR α x h J phiM (v / aProd f) = C := by
    intro f hf'
    obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hf'
    set w := v / aProd f with hwdef
    have hvw : v = aProd f * w := (Nat.mul_div_cancel' hd).symm
    have hw0 : w ≠ 0 := by intro h0; rw [h0, mul_zero] at hvw; exact hv hvw
    have hfw : ∀ i : J, ¬ f i ∣ w := by
      intro i hi
      have h1 : f i ∣ aProd f := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      have h2 : f i ^ 2 ∣ v := by
        rw [hvw, pow_two]; exact mul_dvd_mul h1 hi
      exact hsq i i.2 (f i) (mem_Afam.mp hf i) h2
    -- sinal
    have hg : gV h v = (-1) ^ J.card * gV h w := by
      rw [hvw, aProd_eq hx hJ1 hf, gV_extrai hY _ ?_ hw0 ?_, card_image_Afam hx hJ1 hf]
      · intro p hp
        obtain ⟨j, rfl, hj⟩ := mem_image_Afam hf hp
        exact ⟨prime_of_mem_Pint hj, hJY j j.2 (f j) hj⟩
      · intro p hp
        obtain ⟨j, rfl, _⟩ := mem_image_Afam hf hp
        exact hfw j
    have hg' : gV h w = (-1) ^ J.card * gV h v := by
      rw [hg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    -- fator passivo
    have hph : phiM w = phiM v := by rw [hvw, phiM_aProd hx hJ1 hphi hf]
    -- contagens
    have hom : ∀ j ∈ J, (om α x j w : ℝ) + 1 = om α x j v := by
      intro j hj
      rw [hvw, om_aProd_dentro hx hJ1 hf ⟨j, hj⟩ hfw]
      push_cast; ring
    unfold cR
    rw [hg', hph, Finset.prod_congr rfl hom, hC]
  unfold somaRamare
  rw [← Finset.sum_filter, Finset.sum_congr rfl hterm, Finset.sum_const, card_Afam_dvd hx hJ1,
    nsmul_eq_mul]
  by_cases h0 : ∏ j ∈ J, om α x j v = 0
  · -- algum intervalo ativo não é atingido
    obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
    have hu : ∏ j ∈ J, uu α x j v = 0 := Finset.prod_eq_zero hj (uu_def_zero hj0)
    rw [hu, h0]; simp
  · have hu : ∏ j ∈ J, uu α x j v = 1 :=
      Finset.prod_eq_one fun j hj => uu_def_one fun h' => h0 (Finset.prod_eq_zero hj h')
    have hcast : ((∏ j ∈ J, om α x j v : ℕ) : ℝ) = ∏ j ∈ J, (om α x j v : ℝ) := by
      push_cast; rfl
    have hne : (∏ j ∈ J, (om α x j v : ℝ)) ≠ 0 := by
      rw [← hcast]; exact_mod_cast h0
    rw [hu, hcast, hC]
    field_simp
    have hsq1 : ((-1 : ℝ) ^ J.card) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm J.card 2, pow_mul]; norm_num
    rw [hsq1, mul_one]

/-- **Cota (Lichtman (6.4))**: |Σ_{f, aProd f | v} c(v/aProd f)| ≤ H·#{k | v : k < Y}. -/
theorem ramare_cota (hx : 1 ≤ x) {h : ℕ → ℝ} {Y H : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0)
    (hH : ∀ k, |h k| ≤ H) {J : Finset ℕ} (hJ1 : ∀ j ∈ J, 1 ≤ j)
    {phiM : ℕ → ℝ} (hphi1 : ∀ N, |phiM N| ≤ 1) {v : ℕ} (hv : v ≠ 0) :
    |somaRamare α x h J phiM v|
      ≤ H * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := by
  set τv : ℝ := ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) with hτv
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  unfold somaRamare
  rw [← Finset.sum_filter]
  by_cases h0 : ∏ j ∈ J, om α x j v = 0
  · have : (Afam α x J).filter (fun f => aProd f ∣ v) = ∅ := by
      rw [← Finset.card_eq_zero, card_Afam_dvd hx hJ1, h0]
    rw [this, Finset.sum_empty, abs_zero]
    exact mul_nonneg hH0 (Nat.cast_nonneg _)
  · have hP : (0 : ℝ) < ∏ j ∈ J, (om α x j v : ℝ) := by
      have : (0 : ℝ) < ((∏ j ∈ J, om α x j v : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      push_cast at this; exact this
    have hterm : ∀ f ∈ (Afam α x J).filter (fun f => aProd f ∣ v),
        |cR α x h J phiM (v / aProd f)| ≤ H * τv / ∏ j ∈ J, (om α x j v : ℝ) := by
      intro f hf'
      obtain ⟨hf, hd⟩ := Finset.mem_filter.mp hf'
      have hτ0 : 0 ≤ τv := Nat.cast_nonneg _
      have hgw : |gV h (v / aProd f)| ≤ H * τv := by
        have hsub : ((v / aProd f).divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card
            ≤ (v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _
            (Nat.divisors_subset_of_dvd hv (Nat.div_dvd_of_dvd hd)))
        calc |gV h (v / aProd f)|
            ≤ H * (((v / aProd f).divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) :=
              abs_gV_le hY hH (v / aProd f)
          _ ≤ H * τv := by
              apply mul_le_mul_of_nonneg_left _ hH0
              rw [hτv]; exact_mod_cast hsub
      have hden : ∏ j ∈ J, (om α x j v : ℝ) ≤ ∏ j ∈ J, ((om α x j (v / aProd f) : ℝ) + 1) := by
        apply Finset.prod_le_prod₀
        · intro j _; exact Nat.cast_nonneg _
        · intro j hj
          exact_mod_cast om_le_om_div hx hJ1 hf ⟨j, hj⟩ hd
      have hD := den_pos (α := α) (x := x) J (v / aProd f)
      have hq : (∏ j ∈ J, (om α x j v : ℝ)) / ∏ j ∈ J, ((om α x j (v / aProd f) : ℝ) + 1) ≤ 1 :=
        (div_le_one hD).mpr hden
      unfold cR
      rw [abs_div, abs_mul, abs_of_pos hD, le_div_iff₀ hP]
      calc |gV h (v / aProd f)| * |phiM (v / aProd f)|
            / (∏ j ∈ J, ((om α x j (v / aProd f) : ℝ) + 1)) * ∏ j ∈ J, (om α x j v : ℝ)
          = (|gV h (v / aProd f)| * |phiM (v / aProd f)|) *
              ((∏ j ∈ J, (om α x j v : ℝ)) / ∏ j ∈ J, ((om α x j (v / aProd f) : ℝ) + 1)) := by
            ring
        _ ≤ (H * τv) * 1 := by
            have hin : |gV h (v / aProd f)| * |phiM (v / aProd f)| ≤ H * τv := by
              calc |gV h (v / aProd f)| * |phiM (v / aProd f)| ≤ (H * τv) * 1 :=
                    mul_le_mul hgw (hphi1 _) (abs_nonneg _) (mul_nonneg hH0 hτ0)
                _ = H * τv := mul_one _
            exact mul_le_mul hin hq (div_nonneg hP.le hD.le) (mul_nonneg hH0 hτ0)
        _ = H * τv := mul_one _
    calc |∑ f ∈ (Afam α x J).filter (fun f => aProd f ∣ v), cR α x h J phiM (v / aProd f)|
        ≤ ∑ f ∈ (Afam α x J).filter (fun f => aProd f ∣ v), |cR α x h J phiM (v / aProd f)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ (Afam α x J).filter (fun f => aProd f ∣ v),
            H * τv / ∏ j ∈ J, (om α x j v : ℝ) := Finset.sum_le_sum hterm
      _ = H * τv := by
          rw [Finset.sum_const, card_Afam_dvd hx hJ1, nsmul_eq_mul]
          push_cast
          field_simp

/-! ## 5. Padrões -/

/-- O conjunto de intervalos atingidos por `N` é exatamente `H`. -/
noncomputable def padrao (α x : ℝ) (B : ℕ) (H : Finset ℕ) (N : ℕ) : ℝ :=
  (∏ j ∈ H, uu α x j N) * ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N)

theorem soma_padroes (B N : ℕ) :
    ∑ H ∈ (Finset.Icc 1 B).powerset, padrao α x B H N = 1 := by
  unfold padrao
  rw [← Finset.prod_add]
  simp

/-- `H` é típico se alguma classe de índices mod 3 tem pelo menos `k` elementos de `H`. -/
def tipico (k : ℕ) (H : Finset ℕ) : Prop := ∃ c, c < 3 ∧ k ≤ (H.filter (fun j => j % 3 = c)).card

open Classical in
/-- Os `k` intervalos ativos de um `H` típico (numa mesma classe mod 3). -/
noncomputable def ativo (k : ℕ) (H : Finset ℕ) : Finset ℕ :=
  if h : tipico k H then
    Classical.choose (Finset.exists_subset_card_eq (Classical.choose_spec h).2)
  else ∅

theorem ativo_spec {k : ℕ} {H : Finset ℕ} (hH : tipico k H) :
    ativo k H ⊆ H ∧ (ativo k H).card = k ∧
      ∀ i ∈ ativo k H, ∀ j ∈ ativo k H, i < j → i + 3 ≤ j := by
  classical
  unfold ativo
  simp only [hH, ↓reduceDIte]
  set c := Classical.choose hH
  have hc := Classical.choose_spec hH
  have hs := Classical.choose_spec (Finset.exists_subset_card_eq hc.2)
  refine ⟨hs.1.trans (Finset.filter_subset _ _), hs.2, fun i hi j hj hij => ?_⟩
  have hi' := (Finset.mem_filter.mp (hs.1 hi)).2
  have hj' := (Finset.mem_filter.mp (hs.1 hj)).2
  omega

/-- O fator passivo. -/
noncomputable def passivo (α x : ℝ) (B k : ℕ) (H : Finset ℕ) (N : ℕ) : ℝ :=
  (∏ j ∈ H \ ativo k H, uu α x j N) * ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N)

theorem padrao_eq {B k : ℕ} {H : Finset ℕ} (hH : tipico k H) (N : ℕ) :
    padrao α x B H N = (∏ j ∈ ativo k H, uu α x j N) * passivo α x B k H N := by
  unfold padrao passivo
  rw [← Finset.prod_sdiff (ativo_spec hH).1]
  ring

theorem passivo_mul (hx : 1 ≤ x) {B k : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B)
    (hH : tipico k H) {j : ℕ} (hj : j ∈ ativo k H) {p : ℕ} (hp : p ∈ Pint α x j) (w : ℕ) :
    passivo α x B k H (p * w) = passivo α x B k H w := by
  have hjH : j ∈ H := (ativo_spec hH).1 hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (hHB hjH)).1
  have hfora : ∀ i, 1 ≤ i → i ≠ j → om α x i (p * w) = om α x i w := by
    intro i hi hij
    refine om_mul_fora (prime_of_mem_Pint hp) (fun hpi => ?_) w
    exact Finset.disjoint_left.mp (Pint_disjoint hx hj1 hi (Ne.symm hij)) hp hpi
  have huu : ∀ i, 1 ≤ i → i ≠ j → uu α x i (p * w) = uu α x i w := by
    intro i hi hij; unfold uu; rw [hfora i hi hij]
  unfold passivo
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hiH := (Finset.mem_sdiff.mp hi).1
    exact huu i (Finset.mem_Icc.mp (hHB hiH)).1
      (fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hj))
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_sdiff.mp hi
    rw [huu i (Finset.mem_Icc.mp hi'.1).1 (fun h => hi'.2 (h ▸ hjH))]

theorem passivo_nonneg (B k : ℕ) (H : Finset ℕ) (N : ℕ) : 0 ≤ passivo α x B k H N := by
  unfold passivo
  apply mul_nonneg
  · exact Finset.prod_nonneg fun j _ => uu_nonneg j N
  · exact Finset.prod_nonneg fun j _ => by linarith [uu_le_one (α := α) (x := x) j N]

theorem passivo_le_one (B k : ℕ) (H : Finset ℕ) (N : ℕ) : passivo α x B k H N ≤ 1 := by
  unfold passivo
  have h1 : ∏ j ∈ H \ ativo k H, uu α x j N ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => uu_nonneg j N) (fun j _ => uu_le_one j N)
  have h2 : 0 ≤ ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N) :=
    Finset.prod_nonneg fun j _ => by linarith [uu_le_one (α := α) (x := x) j N]
  have h3 : ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => by linarith [uu_le_one (α := α) (x := x) j N])
      (fun j _ => by linarith [uu_nonneg (α := α) (x := x) j N])
  calc (∏ j ∈ H \ ativo k H, uu α x j N) * ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N)
      ≤ 1 * 1 := mul_le_mul h1 h3 h2 zero_le_one
    _ = 1 := one_mul 1

theorem passivo_abs_le (B k : ℕ) (H : Finset ℕ) (N : ℕ) : |passivo α x B k H N| ≤ 1 := by
  rw [abs_of_nonneg (passivo_nonneg B k H N)]; exact passivo_le_one B k H N

theorem padrao_nonneg (B : ℕ) (H : Finset ℕ) (N : ℕ) : 0 ≤ padrao α x B H N := by
  unfold padrao
  apply mul_nonneg
  · exact Finset.prod_nonneg fun j _ => uu_nonneg j N
  · exact Finset.prod_nonneg fun j _ => by linarith [uu_le_one (α := α) (x := x) j N]

/-- `ψ_H(N) ≤ ∏_{j ∈ [1,B]∖H} (1 − u_j(N))`. -/
theorem padrao_le_crivo (B : ℕ) (H : Finset ℕ) (N : ℕ) :
    padrao α x B H N ≤ ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N) := by
  unfold padrao
  have h1 : ∏ j ∈ H, uu α x j N ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => uu_nonneg j N) (fun j _ => uu_le_one j N)
  have h2 : 0 ≤ ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N) :=
    Finset.prod_nonneg fun j _ => by linarith [uu_le_one (α := α) (x := x) j N]
  calc (∏ j ∈ H, uu α x j N) * ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N)
      ≤ 1 * ∏ j ∈ Finset.Icc 1 B \ H, (1 - uu α x j N) := mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

end CotaDoVazamento

#print axioms CotaDoVazamento.ramare_bom
#print axioms CotaDoVazamento.ramare_cota
#print axioms CotaDoVazamento.soma_padroes
#print axioms CotaDoVazamento.ativo_spec
#print axioms CotaDoVazamento.passivo_mul
