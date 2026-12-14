/-
# A aresta limpa alargada nos estados com memória   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.11) com Lü–Wang–Wu (4.45)–(4.46): o operador da
  aresta limpa na posição l (sem transferências com a memória), antes de excluir a_i = b_i através da
  aresta, tem norma pequena em L²(m).

DEFINIÇÕES
  chave l σ = (memória, tupla sem a posição l);  posL l σ = (chave, v);  zetaL l σ = ∏ dos primos na posição l.
  kerEnl D l σ σ' = [mesma chave][D ≤ d < 2D][d | det][bom σ][bom σ']·pesoT·∏_i 1/(a_i+1)·H^min(det/d; a, b)
                   (sem a exclusão a_i ≠ b_i e sem o fator (nA+1)^{−k}).
  cL, nL : [mesma chave][d | det]·ψ₁(det/(dY)) e det/d;  DsL, DtL : multiplicadores de ponta
           (D/d)·η(b/Y)·√(∏ν(b_i)) e η(a/Y)·√(∏ν(a_i)) nos estados bons.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `squarefree_prodTup` : o produto de uma família de primos distintos dos intervalos é livre de quadrados.
  * `medM_ins` : m(σ) = ∏ν(b_i)·(∏ν(dt)·∏_{P}ν).
  * `prod_nu_Afam` : ∏ν(a_i) = V^{−1}·∏ 1/(a_i + 1).
  * `cota_ponta` : η(B/Y)²·∏ν(b_i) ≤ 1/(V·Y).
  * `fatora_kerEnl` : kerEnl(s,s') = √(m s')/√(m s)·D_s(s)·D_t(s')·cL·∫₀¹ 𝟙_𝔪(θ)e(θ(det/d + 2B − 2A))dθ.
  * `diag_blocos` : operador bloco-diagonal nas chaves.
  * `norma_enl` : Σ_s m(s)|Σ_{s'} kerEnl(s,s')u(s')|² ≤ (VY)^{−2}·21·Cbloco(2816, Y, ⌊L^{A₀}⌋, N, Ξ)²·Σ m|u|²,
    se 1 ≤ DYM, 1 ≤ Y, 1 ≤ N, Ξ > 0 e 1/(N+1) + Ξ/Y ≤ 2L^{A₀}/Y.

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0.

DE ONDE VÊM AS HIPÓTESES
  * Hip, HipSup: Lichtman (3.1), (6.1), §11.
-/
import H13Conversao
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Lemas auxiliares -/

/-- `d = ∏ dt` é livre de quadrados. -/
theorem squarefree_prodTup (HS : O.HipSup) {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) :
    Squarefree (prodTup t) := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  have hmem := mem_Tup.mp ht
  unfold prodTup
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ i' _ hii'
    refine Nat.coprime_iff_isRelPrime.mp ?_
    apply Nat.Coprime.prod_left; intro l _
    apply Nat.Coprime.prod_right; intro l' _
    have hp := prime_of_mem_Pint ((hmem i).1 l)
    have hp' := prime_of_mem_Pint ((hmem i').1 l')
    rw [Nat.coprime_primes hp hp']
    intro heq
    have hne : (i : ℕ) ≠ i' := fun h => hii' (Subtype.ext h)
    exact Finset.disjoint_left.mp (hdisj i i.2 i' i'.2 hne) ((hmem i).1 l) (heq ▸ (hmem i').1 l')
  · intro i _
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro l _ l' _ hll'
      refine Nat.coprime_iff_isRelPrime.mp ?_
      have hp := prime_of_mem_Pint ((hmem i).1 l)
      have hp' := prime_of_mem_Pint ((hmem i).1 l')
      rw [Nat.coprime_primes hp hp']
      exact fun h => hll' ((hmem i).2 h)
    · intro l _
      exact (prime_of_mem_Pint ((hmem i).1 l)).prime.squarefree

/-- A medida de um estado separada na posição `l`. -/
theorem medM_ins {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (l : O.J → Fin (O.nA + 1)) :
    O.medM s.1 = (∏ i : O.J, O.nuP (bPos s.1.2.1 l i)) *
      ((∏ i : O.J, ∏ j : Fin O.nA, O.nuP (dPos s.1.2.1 l i j)) * ∏ q ∈ s.1.2.2, O.nuP q.1) := by
  have h : ∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (s.1.2.1 i j) =
      (∏ i : O.J, O.nuP (bPos s.1.2.1 l i)) * ∏ i : O.J, ∏ j : Fin O.nA, O.nuP (dPos s.1.2.1 l i j) := by
    rw [← prod_nu_ins l (bPos s.1.2.1 l) (dPos s.1.2.1 l), ins_bPos_dPos]
  unfold medM
  rw [h]
  ring

/-- `∏ ν(a_i) = V^{−1}·∏ 1/(a_i + 1)`. -/
theorem prod_nu_Afam (HS : O.HipSup) {a : O.J → ℕ} (ha : a ∈ Afam O.α O.x O.J) :
    ∏ i : O.J, O.nuP (a i) = 1 / O.V * ∏ i : O.J, 1 / ((a i : ℝ) + 1) := by
  have hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i') :=
    fun i hi i' hi' h => Pint_disjoint HS.hx (HS.hJ1 i hi) (HS.hJ1 i' hi') h
  unfold V
  rw [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [nuP_eq hdisj i.2 ((mem_Afam.mp ha) i), one_div, one_div, mul_inv]

/-- O multiplicador de ponta: `η(B/Y)²·∏ν(b_i) ≤ 1/(V·Y)`. -/
theorem cota_ponta {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {b : O.J → ℕ} (hb : b ∈ Afam O.α O.x O.J) :
    O.η ((aProd b : ℝ) / O.Y) ^ 2 * ∏ i : O.J, O.nuP (b i) ≤ 1 / (O.V * O.Y) := by
  have hY := H.hY
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  by_cases h0 : O.η ((aProd b : ℝ) / O.Y) = 0
  · rw [h0]
    have : (0 : ℝ) ≤ 1 / (O.V * O.Y) := by positivity
    simpa using this
  · obtain ⟨h1, _⟩ := H.hηs _ h0
    have hBY : O.Y ≤ (aProd b : ℝ) := by rwa [le_div_iff₀ hY, one_mul] at h1
    have hη2 : O.η ((aProd b : ℝ) / O.Y) ^ 2 ≤ 1 := by
      have := H.hη1 ((aProd b : ℝ) / O.Y); have := H.hη0 ((aProd b : ℝ) / O.Y); nlinarith
    have hprod : ∏ i : O.J, O.nuP (b i) ≤ 1 / (O.V * aProd b) := by
      calc ∏ i : O.J, O.nuP (b i) ≤ ∏ i : O.J, O.wP i (b i) :=
            Finset.prod_le_prod₀ (fun i _ => nuP_nonneg hV _)
              (fun i _ => nuP_le_wP HS hV i.2 ((mem_Afam.mp hb) i))
        _ = 1 / (O.V * aProd b) := by
            unfold wP V aProd
            push_cast
            rw [one_div, mul_comm, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib,
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [one_div, mul_inv, mul_comm]
    have hBpos : (0 : ℝ) < aProd b := lt_of_lt_of_le hY hBY
    have h3 : 1 / (O.V * aProd b) ≤ 1 / (O.V * O.Y) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hBY hVpos.le)
    have hp0 : 0 ≤ ∏ i : O.J, O.nuP (b i) := Finset.prod_nonneg (fun i _ => nuP_nonneg hV _)
    calc O.η ((aProd b : ℝ) / O.Y) ^ 2 * ∏ i : O.J, O.nuP (b i)
        ≤ 1 * (1 / (O.V * aProd b)) := mul_le_mul hη2 hprod hp0 zero_le_one
      _ ≤ 1 / (O.V * O.Y) := by rw [one_mul]; exact h3


/-! ## 2. O operador alargado da aresta limpa e a sua fatoração -/

/-- A chave do bloco na posição `l`: a memória e a tupla sem a posição `l`. -/
def chave (l : O.J → Fin (O.nA + 1)) (σ : O.EstM) : Finset (ℕ × ℕ) × (O.J → Fin O.nA → ℕ) :=
  (σ.2.2, dPos σ.2.1 l)

open Classical in
/-- O núcleo alargado da aresta limpa na posição `l` (sem a exclusão `a_i ≠ b_i`, sem o fator
`(nA+1)^{−k}`). -/
noncomputable def kerEnl (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) (σ σ' : O.EstM) : ℂ :=
  if chave l σ = chave l σ' ∧ Dd ≤ (prodTup (dPos σ.2.1 l) : ℝ) ∧
      (prodTup (dPos σ.2.1 l) : ℝ) < 2 * Dd ∧ (prodTup (dPos σ.2.1 l) : ℤ) ∣ detN σ.1 σ'.1 ∧
      O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1) then
    ((O.pesoT Dd l (σ.1, σ.2.1) (σ'.1, σ'.2.1) *
      ∏ i : O.J, (1 / ((σ'.2.1 i (l i) : ℝ) + 1)) : ℝ) : ℂ) *
      Hmin O.L O.A₀ O.Y (detN σ.1 σ'.1 / (prodTup (dPos σ.2.1 l) : ℤ))
        (aProd (bPos σ'.2.1 l)) (aProd (bPos σ.2.1 l))
  else 0

/-- A posição com a chave. -/
def posL (l : O.J → Fin (O.nA + 1)) (σ : O.EstM) :
    (Finset (ℕ × ℕ) × (O.J → Fin O.nA → ℕ)) × (ℕ × ℕ) := (chave l σ, σ.1)

/-- O produto dos primos na posição `l`. -/
def zetaL (l : O.J → Fin (O.nA + 1)) (σ : O.EstM) : ℤ := (aProd (bPos σ.2.1 l) : ℤ)

open Classical in
/-- O coeficiente de posição: `[mesma chave][d | det]·ψ₁(det/(dY))`. -/
noncomputable def cL (O : DadosOp) (k k' : (Finset (ℕ × ℕ) × (O.J → Fin O.nA → ℕ)) × (ℕ × ℕ)) : ℂ :=
  if k.1 = k'.1 ∧ (prodTup k.1.2 : ℤ) ∣ detN k.2 k'.2 then
    (psi1 (((detN k.2 k'.2 / prodTup k.1.2 : ℤ) : ℝ) / O.Y) : ℂ) else 0

/-- A frequência de posição `det/d`. -/
def nL {O : DadosOp} (k k' : (Finset (ℕ × ℕ) × (O.J → Fin O.nA → ℕ)) × (ℕ × ℕ)) : ℤ :=
  detN k.2 k'.2 / prodTup k.1.2

open Classical in
/-- O multiplicador da fonte. -/
noncomputable def DsL (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) (σ : O.EstM) : ℂ :=
  ((if O.bomL (σ.1, σ.2.1) ∧ Dd ≤ (prodTup (dPos σ.2.1 l) : ℝ) ∧
      (prodTup (dPos σ.2.1 l) : ℝ) < 2 * Dd then
    Dd / (prodTup (dPos σ.2.1 l) : ℝ) * O.η ((aProd (bPos σ.2.1 l) : ℝ) / O.Y) *
      Real.sqrt (∏ i : O.J, O.nuP (bPos σ.2.1 l i))
  else 0 : ℝ) : ℂ)

open Classical in
/-- O multiplicador do alvo. -/
noncomputable def DtL (l : O.J → Fin (O.nA + 1)) (σ : O.EstM) : ℂ :=
  ((if O.bomL (σ.1, σ.2.1) then
    O.η ((aProd (bPos σ.2.1 l) : ℝ) / O.Y) * Real.sqrt (∏ i : O.J, O.nuP (bPos σ.2.1 l i))
  else 0 : ℝ) : ℂ)

theorem razao_sqrt {ma mb κ : ℝ} (ha : 0 ≤ ma) (hb : 0 < mb) (hk : 0 < κ) :
    Real.sqrt (ma * κ) / Real.sqrt (mb * κ) * Real.sqrt mb * Real.sqrt ma = ma := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb.le]
  have h1 : 0 < Real.sqrt mb := Real.sqrt_pos.mpr hb
  have h2 : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hk
  field_simp
  rw [Real.sq_sqrt ha]

open Classical in
/-- **A fatoração do núcleo alargado** (LWW (4.45)). -/
theorem fatora_kerEnl {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B : ℕ} (l : O.J → Fin (O.nA + 1))
    (s s' : O.SM Dd B) :
    O.kerEnl Dd l s.1 s'.1 =
      ((Real.sqrt (O.medM s'.1) / Real.sqrt (O.medM s.1) : ℝ) : ℂ) * O.DsL Dd l s.1 *
        O.DtL l s'.1 * O.cL (O.posL l s.1) (O.posL l s'.1) *
        ∫ θ in (0 : ℝ)..1, (arcoMaior O.L O.A₀ O.Y)ᶜ.indicator
          (fun θ => ee (θ * ((nL (O.posL l s.1) (O.posL l s'.1) + 2 * O.zetaL l s.1 -
            2 * O.zetaL l s'.1 : ℤ) : ℝ))) θ := by
  set d := prodTup (dPos s.1.2.1 l) with hd
  by_cases hall : O.chave l s.1 = O.chave l s'.1 ∧ Dd ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Dd ∧
      (d : ℤ) ∣ detN s.1.1 s'.1.1 ∧ O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)
  · obtain ⟨hk, hD1, hD2, hdv, hb1, hb2⟩ := hall
    have hP : s'.1.2.2 = s.1.2.2 := (congrArg Prod.fst hk).symm
    have hdt : dPos s'.1.2.1 l = dPos s.1.2.1 l := (congrArg Prod.snd hk).symm
    unfold kerEnl
    rw [if_pos ⟨hk, hD1, hD2, hdv, hb1, hb2⟩]
    unfold DsL DtL cL posL nL zetaL
    simp only
    rw [if_pos ⟨hb1, hD1, hD2⟩, if_pos hb2, if_pos ⟨hk, by simpa [chave] using hdv⟩]
    unfold Hmin fase pesoT
    simp only [chave]
    generalize (∫ θ in (0 : ℝ)..1, (arcoMaior O.L O.A₀ O.Y)ᶜ.indicator
      (fun θ => ee (θ * ((detN s.1.1 s'.1.1 / (d : ℤ) + 2 * (aProd (bPos s.1.2.1 l) : ℤ) -
        2 * (aProd (bPos s'.1.2.1 l) : ℤ) : ℤ) : ℝ))) θ) = J
    -- as medidas
    have ha : bPos s'.1.2.1 l ∈ Afam O.α O.x O.J := bPos_mem_Afam (mem_SM s').1 l
    have hma := prod_nu_Afam HS ha
    set ma := ∏ i : O.J, O.nuP (bPos s'.1.2.1 l i) with hma_def
    set mb := ∏ i : O.J, O.nuP (bPos s.1.2.1 l i) with hmb_def
    set κ := (∏ i : O.J, ∏ j : Fin O.nA, O.nuP (dPos s.1.2.1 l i j)) * ∏ q ∈ s.1.2.2, O.nuP q.1
      with hκ_def
    have hms : O.medM s.1 = mb * κ := medM_ins s l
    have hms' : O.medM s'.1 = ma * κ := by rw [medM_ins s' l, hdt, hP]
    have hmb0 : 0 < mb := Finset.prod_pos (fun i _ => nuP_pos HS hV i.2 (tup_mem s i (l i)))
    have hma0 : 0 ≤ ma := Finset.prod_nonneg (fun i _ => nuP_nonneg hV _)
    have hκ0 : 0 < κ := by
      have h1 := medM_pos HS hV s
      rw [hms] at h1
      exact pos_of_mul_pos_right h1 hmb0.le
    have hrs := razao_sqrt hma0 hmb0 hκ0
    rw [hms, hms']
    have e1 : (∏ i : O.J, (1 / ((s'.1.2.1 i (l i) : ℝ) + 1))) = O.V * ma := by
      rw [hma]
      have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
      simp only [bPos]
      field_simp
    rw [e1]
    push_cast
    have hrs' : ((Real.sqrt (ma * κ) : ℂ) / (Real.sqrt (mb * κ) : ℂ)) * (Real.sqrt mb : ℂ) *
        (Real.sqrt ma : ℂ) = (ma : ℂ) := by exact_mod_cast hrs
    have hVne : (O.V : ℂ) ≠ 0 := by
      have : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
      exact_mod_cast this.ne'
    calc ((Dd : ℂ) / (d : ℂ) / (O.V : ℂ) * (O.η ((aProd (bPos s'.1.2.1 l) : ℝ) / O.Y) : ℂ) *
          (O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) : ℂ) * ((O.V : ℂ) * (ma : ℂ))) *
          ((psi1 (((detN s.1.1 s'.1.1 / (d : ℤ) : ℤ) : ℝ) / O.Y) : ℂ) * J)
        = (Dd : ℂ) / (d : ℂ) * (O.η ((aProd (bPos s'.1.2.1 l) : ℝ) / O.Y) : ℂ) *
          (O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) : ℂ) *
          (((Real.sqrt (ma * κ) : ℂ) / (Real.sqrt (mb * κ) : ℂ)) * (Real.sqrt mb : ℂ) *
            (Real.sqrt ma : ℂ)) *
          ((psi1 (((detN s.1.1 s'.1.1 / (d : ℤ) : ℤ) : ℝ) / O.Y) : ℂ) * J) := by
          rw [hrs']; field_simp
      _ = _ := by ring
  · have hL : O.kerEnl Dd l s.1 s'.1 = 0 := by
      unfold kerEnl; rw [if_neg hall]
    rw [hL]
    simp only [not_and_or] at hall
    rcases hall with h | h | h | h | h | h
    · have : O.cL (O.posL l s.1) (O.posL l s'.1) = 0 := by
        unfold cL posL; rw [if_neg (fun h' => h h'.1)]
      rw [this]; ring
    · have : O.DsL Dd l s.1 = 0 := by
        unfold DsL; rw [if_neg (fun h' => h h'.2.1)]; simp
      rw [this]; ring
    · have : O.DsL Dd l s.1 = 0 := by
        unfold DsL; rw [if_neg (fun h' => h h'.2.2)]; simp
      rw [this]; ring
    · have : O.cL (O.posL l s.1) (O.posL l s'.1) = 0 := by
        unfold cL posL; rw [if_neg (fun h' => h (by simpa [chave] using h'.2))]
      rw [this]; ring
    · have : O.DsL Dd l s.1 = 0 := by
        unfold DsL; rw [if_neg (fun h' => h h'.1)]; simp
      rw [this]; ring
    · have : O.DtL l s'.1 = 0 := by
        unfold DtL; rw [if_neg h]; simp
      rw [this]; ring


/-! ## 3. Bloco-diagonal nas chaves -/

theorem diag_blocos {κ α : Type*} [DecidableEq κ] [DecidableEq α] (V : Finset (κ × α))
    (M : κ × α → κ × α → ℂ) (hM : ∀ k ℓ, k.1 ≠ ℓ.1 → M k ℓ = 0) {Λ : ℝ}
    (hblk : ∀ b : κ, ∀ u : κ × α → ℂ,
      ∑ k ∈ V.filter (fun k => k.1 = b), ‖∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = b), M k ℓ * u ℓ‖ ^ 2 ≤
        Λ ^ 2 * ∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = b), ‖u ℓ‖ ^ 2)
    (u : κ × α → ℂ) :
    ∑ k ∈ V, ‖∑ ℓ ∈ V, M k ℓ * u ℓ‖ ^ 2 ≤ Λ ^ 2 * ∑ ℓ ∈ V, ‖u ℓ‖ ^ 2 := by
  have hrest : ∀ k ∈ V, ∑ ℓ ∈ V, M k ℓ * u ℓ =
      ∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = k.1), M k ℓ * u ℓ := by
    intro k _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    by_cases h : ℓ.1 = k.1
    · rw [if_pos h]
    · rw [if_neg h, hM k ℓ (fun h' => h h'.symm), zero_mul]
  calc ∑ k ∈ V, ‖∑ ℓ ∈ V, M k ℓ * u ℓ‖ ^ 2
      = ∑ b ∈ V.image Prod.fst, ∑ k ∈ V.filter (fun k => k.1 = b),
          ‖∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = b), M k ℓ * u ℓ‖ ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := V.image Prod.fst)
          (fun k hk => Finset.mem_image_of_mem Prod.fst hk)]
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
        obtain ⟨hkV, hkb⟩ := Finset.mem_filter.mp hk
        rw [hrest k hkV, hkb]
    _ ≤ ∑ b ∈ V.image Prod.fst, Λ ^ 2 * ∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = b), ‖u ℓ‖ ^ 2 :=
        Finset.sum_le_sum (fun b _ => hblk b u)
    _ = Λ ^ 2 * ∑ b ∈ V.image Prod.fst, ∑ ℓ ∈ V.filter (fun ℓ => ℓ.1 = b), ‖u ℓ‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = Λ ^ 2 * ∑ ℓ ∈ V, ‖u ℓ‖ ^ 2 := by
        rw [Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem Prod.fst hk)]

/-- Somas num bloco de chave fixa como somas nas posições. -/
theorem soma_bloco_pos {κ α : Type*} [DecidableEq κ] [DecidableEq α] (V : Finset (κ × α)) (b : κ)
    (F : κ × α → ℝ) :
    ∑ k ∈ V.filter (fun k => k.1 = b), F k =
      ∑ v ∈ (V.filter (fun k => k.1 = b)).image Prod.snd, F (b, v) := by
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have h := (Finset.mem_filter.mp hk).2
    rw [← h]
  · intro k hk k' hk' h
    exact Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hk').2.symm) h

theorem soma_bloco_posC {κ α : Type*} [DecidableEq κ] [DecidableEq α] (V : Finset (κ × α)) (b : κ)
    (F : κ × α → ℂ) :
    ∑ k ∈ V.filter (fun k => k.1 = b), F k =
      ∑ v ∈ (V.filter (fun k => k.1 = b)).image Prod.snd, F (b, v) := by
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun k hk => ?_)
    have h := (Finset.mem_filter.mp hk).2
    rw [← h]
  · intro k hk k' hk' h
    exact Prod.ext ((Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hk').2.symm) h

/-! ## 4. A cota do operador alargado -/

open Classical in
/-- **A aresta limpa alargada** (Lichtman (11.11), LWW (4.45)–(4.46)): para cada posição `l`,
`‖E^{enl}_l‖² ≤ (VY)^{−2}·21·Cbloco(2816)²` em L²(m). -/
theorem norma_enl {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 1 ≤ Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y) (l : O.J → Fin (O.nA + 1))
    (u : O.SM Dd B → ℂ) :
    ∑ s : O.SM Dd B, O.medM s.1 * ‖∑ s', O.kerEnl Dd l s.1 s'.1 * u s'‖ ^ 2 ≤
      (1 / (O.V * O.Y)) ^ 2 * (21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2) *
        ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 := by
  have hY := H.hY
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  set Vp := ((Finset.univ : Finset (O.SM Dd B)).filter
    (fun s => O.bomL (s.1.1, s.1.2.1))).image (fun s => O.posL l s.1) with hVp
  set G := (Finset.univ : Finset (O.SM Dd B)).image (fun s => O.zetaL l s.1) with hG
  -- injetividade
  have hinj : ∀ s s' : O.SM Dd B, O.posL l s.1 = O.posL l s'.1 → O.zetaL l s.1 = O.zetaL l s'.1 →
      s = s' := by
    intro s s' h1 h2
    have hk : O.chave l s.1 = O.chave l s'.1 := congrArg Prod.fst h1
    have hv : s.1.1 = s'.1.1 := congrArg Prod.snd h1
    have hP : s.1.2.2 = s'.1.2.2 := congrArg Prod.fst hk
    have hdt : dPos s.1.2.1 l = dPos s'.1.2.1 l := congrArg Prod.snd hk
    have hb : bPos s.1.2.1 l = bPos s'.1.2.1 l := by
      have h2' : aProd (bPos s.1.2.1 l) = aProd (bPos s'.1.2.1 l) := by
        unfold zetaL at h2; exact_mod_cast h2
      exact aProd_inj HS.hx HS.hJ1 (bPos_mem_Afam (mem_SM s).1 l) (bPos_mem_Afam (mem_SM s').1 l) h2'
    have ht : s.1.2.1 = s'.1.2.1 := by
      rw [← ins_bPos_dPos s.1.2.1 l, ← ins_bPos_dPos s'.1.2.1 l, hb, hdt]
    exact Subtype.ext (Prod.ext hv (Prod.ext ht hP))
  -- os multiplicadores
  have hpt : ∀ s : O.SM Dd B, O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) *
      Real.sqrt (∏ i : O.J, O.nuP (bPos s.1.2.1 l i)) ≤ Real.sqrt (1 / (O.V * O.Y)) := by
    intro s
    have h0 := H.hη0 ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y)
    have hp0 : 0 ≤ ∏ i : O.J, O.nuP (bPos s.1.2.1 l i) :=
      Finset.prod_nonneg (fun i _ => nuP_nonneg hV _)
    rw [show O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) =
      Real.sqrt (O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) ^ 2) by rw [Real.sqrt_sq h0],
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (cota_ponta H HS hV (bPos_mem_Afam (mem_SM s).1 l))
  have hDs : ∀ s : O.SM Dd B, ‖O.DsL Dd l s.1‖ ≤ Real.sqrt (1 / (O.V * O.Y)) := by
    intro s
    unfold DsL
    rw [Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · obtain ⟨_, hD1, _⟩ := h
      have hd0 : (0 : ℝ) < prodTup (dPos s.1.2.1 l) := lt_of_lt_of_le hD hD1
      have hq : Dd / (prodTup (dPos s.1.2.1 l) : ℝ) ≤ 1 := by rw [div_le_one hd0]; exact hD1
      have hq0 : 0 ≤ Dd / (prodTup (dPos s.1.2.1 l) : ℝ) := by positivity
      have h0 := H.hη0 ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y)
      rw [abs_of_nonneg (by positivity)]
      calc Dd / (prodTup (dPos s.1.2.1 l) : ℝ) * O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) *
            Real.sqrt (∏ i : O.J, O.nuP (bPos s.1.2.1 l i))
          ≤ 1 * (O.η ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y) *
            Real.sqrt (∏ i : O.J, O.nuP (bPos s.1.2.1 l i))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hq (by positivity)
        _ ≤ _ := by rw [one_mul]; exact hpt s
    · rw [abs_zero]; exact Real.sqrt_nonneg _
  have hDt : ∀ s : O.SM Dd B, ‖O.DtL l s.1‖ ≤ Real.sqrt (1 / (O.V * O.Y)) := by
    intro s
    unfold DtL
    rw [Complex.norm_real, Real.norm_eq_abs]
    split_ifs with h
    · have h0 := H.hη0 ((aProd (bPos s.1.2.1 l) : ℝ) / O.Y)
      rw [abs_of_nonneg (by positivity)]
      exact hpt s
    · rw [abs_zero]; exact Real.sqrt_nonneg _
  have hsS : ∀ s : O.SM Dd B, O.DsL Dd l s.1 ≠ 0 → O.posL l s.1 ∈ Vp ∧ O.zetaL l s.1 ∈ G := by
    intro s h
    refine ⟨Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
      Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    by_contra hb
    apply h
    unfold DsL
    rw [if_neg (fun h' => hb h'.1)]
    simp
  have hsT : ∀ s : O.SM Dd B, O.DtL l s.1 ≠ 0 → O.posL l s.1 ∈ Vp ∧ O.zetaL l s.1 ∈ G := by
    intro s h
    refine ⟨Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩,
      Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    by_contra hb
    apply h
    unfold DtL
    rw [if_neg hb]
    simp
  -- a cota das matrizes de posição
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hDYM0 : 0 < Dd * O.Y * O.M := by linarith
  have hΛ : ∀ θ ∈ (arcoMaior O.L O.A₀ O.Y)ᶜ, ∀ w : (Finset (ℕ × ℕ) × (O.J → Fin O.nA → ℕ)) ×
      (ℕ × ℕ) → ℂ,
      ∑ k ∈ Vp, ‖∑ ℓ ∈ Vp, O.cL k ℓ * ee (θ * nL k ℓ) * w ℓ‖ ^ 2 ≤
        (Real.sqrt 21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ) ^ 2 * ∑ ℓ ∈ Vp, ‖w ℓ‖ ^ 2 := by
    intro θ hθ w
    have hθ' := longe_de_menor hθ
    have hsq21 : (Real.sqrt 21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ) ^ 2 =
        21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    apply diag_blocos Vp (fun k ℓ => O.cL k ℓ * ee (θ * nL k ℓ))
    · intro k ℓ h
      unfold cL
      rw [if_neg (fun h' => h h'.1), zero_mul]
    · intro b u'
      by_cases hne : (Vp.filter (fun k => k.1 = b)).Nonempty
      · obtain ⟨k₀, hk₀⟩ := hne
        obtain ⟨hk₀V, hk₀b⟩ := Finset.mem_filter.mp hk₀
        obtain ⟨s₀, hs₀, hs₀k⟩ := Finset.mem_image.mp hk₀V
        have hb2 : b.2 = dPos s₀.1.2.1 l := by
          rw [← hk₀b, ← hs₀k]; rfl
        have hdt0 := dPos_mem_Tup (mem_SM s₀).1 l
        have hd0 : 0 < prodTup b.2 := by rw [hb2]; exact prodTup_pos hdt0
        have hsqf : Squarefree (prodTup b.2) := by rw [hb2]; exact squarefree_prodTup HS hdt0
        set W := (Vp.filter (fun k => k.1 = b)).image Prod.snd with hW
        have hWV : ∀ v ∈ W, ⌈Dd * O.Y * O.M⌉₊ ≤ v.1 ∧ v.1 ≤ 16 * ⌈Dd * O.Y * O.M⌉₊ ∧
            Nat.Coprime v.1 v.2 ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ O.Y ^ (1 / 5 : ℝ) → ∀ k : ℤ,
              O.Y ^ (-(7 / 10 : ℝ)) < |(m : ℝ) * (prodTup b.2 : ℕ) * rV v - k| := by
          intro v hv
          obtain ⟨k, hk, hkv⟩ := Finset.mem_image.mp hv
          obtain ⟨hkV, hkb⟩ := Finset.mem_filter.mp hk
          obtain ⟨s, hs, hsk⟩ := Finset.mem_image.mp hkV
          have hgood := (Finset.mem_filter.mp hs).2
          have hvs : v = s.1.1 := by rw [← hkv, ← hsk]; rfl
          have hbs : b.2 = dPos s.1.2.1 l := by rw [← hkb, ← hsk]; rfl
          have hcx := caixaV_limites hDYM0 _ (SM_caixa s)
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hvs]; exact hcx.1
          · rw [hvs]; omega
          · rw [hvs]; exact (mem_SM s).2.2
          · intro m hm1 hm2 k'
            rw [hvs, hbs]
            exact hgood.1 l m hm1 hm2 k'
        have hmp := matriz_posicao hY1 hd0 hsqf hX1 W hWV hN hΞ hδ hθ' (fun v => u' (b, v))
        rw [soma_bloco_pos Vp b (fun k => ‖∑ ℓ ∈ Vp.filter (fun ℓ => ℓ.1 = b),
          (O.cL k ℓ * ee (θ * nL k ℓ)) * u' ℓ‖ ^ 2), soma_bloco_pos Vp b (fun ℓ => ‖u' ℓ‖ ^ 2)]
        have e2 : ∀ v ∈ W, ∑ ℓ ∈ Vp.filter (fun ℓ => ℓ.1 = b), (O.cL (b, v) ℓ * ee (θ * nL (b, v) ℓ)) *
            u' ℓ = ∑ v' ∈ W, (if ((prodTup b.2 : ℕ) : ℤ) ∣ detN v v' then
              (psi1 (((detN v v' / (prodTup b.2 : ℕ) : ℤ) : ℝ) / O.Y) : ℂ) *
                ee (θ * ((detN v v' / (prodTup b.2 : ℕ) : ℤ) : ℝ)) else 0) * u' (b, v') := by
          intro v _
          rw [soma_bloco_posC Vp b]
          refine Finset.sum_congr rfl (fun v' _ => ?_)
          unfold cL nL
          simp only [true_and]
          split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun v hv => by rw [e2 v hv]), hsq21]
        exact hmp
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; simp
  have key := conversao_fourier (σ := O.SM Dd B) (fun s => O.medM s.1) (fun s => medM_pos HS hV s)
    (fun s => O.posL l s.1) (fun s => O.zetaL l s.1) hinj Vp G G (fun s => O.DsL Dd l s.1)
    (fun s => O.DtL l s.1) (Real.sqrt_nonneg _) hDs hDt hsS hsT (arcoMaior_mens _ _ _).compl
    O.cL nL hΛ (fun s s' => O.kerEnl Dd l s.1 s'.1) (fun s s' => fatora_kerEnl H HS hV l s s') u
  have hD4 : Real.sqrt (1 / (O.V * O.Y)) ^ 4 = (1 / (O.V * O.Y)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have hL2 : (Real.sqrt 21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ) ^ 2 =
      21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hD4, hL2] at key
  exact key

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.fatora_kerEnl
#print axioms H1Lichtman.DadosOp.norma_enl
