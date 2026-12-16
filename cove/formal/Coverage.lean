import Bridge
import Transfer

namespace Tide
open Cover7
noncomputable section

def decodeMask (m : Nat) : Seven := fun i j k =>
  if i = j ∨ j = k ∨ i = k then 0 else
    if m.testBit (pos i j k) then 1 else 0

def model (i : Fin 1295600) : Seven := decodeMask (seven i.val)

private structure Sym (G : Seven) : Prop where
  z : ∀ i j, G i i j = 0
  sw : ∀ i j k, G i j k = G j i k
  ro : ∀ i j k, G i j k = G j k i

private theorem symFree {G : Seven} (h : Free G) : Sym G :=
  ⟨h.repeatZero,h.swap,h.rotate⟩

private theorem symMask (m : ℕ) (f : V → V) : Sym (sample (decodeMask m) f) where
  z i j := by simp [sample,decodeMask]
  sw i j k := by
    unfold sample decodeMask
    rw [pos_sw (f i) (f j) (f k)]
    have : (f i = f j ∨ f j = f k ∨ f i = f k) ↔
        (f j = f i ∨ f i = f k ∨ f j = f k) := by tauto
    simp only [this]
  ro i j k := by
    unfold sample decodeMask
    rw [pos_ro (f i) (f j) (f k)]
    have : (f i = f j ∨ f j = f k ∨ f i = f k) ↔
        (f j = f k ∨ f k = f i ∨ f j = f i) := by tauto
    simp only [this]

private theorem sortedEq {G H : Seven} (g : Sym G) (h : Sym H) (P : V → Prop)
    (ordered : ∀ i j k : V, i < j → j < k → P k → G i j k = H i j k)
    (i j k : V) (a : P i) (b : P j) (c : P k) : G i j k = H i j k := by
  have ord : ∀ x y z : V, x ≤ y → y ≤ z → P z → G x y z = H x y z := by
    intro x y z xy yz p
    rcases xy.eq_or_lt with rfl|xy
    · rw [g.z, h.z]
    rcases yz.eq_or_lt with rfl|yz
    · rw [g.ro, h.ro, g.z, h.z]
    exact ordered _ _ _ xy yz p
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact ord _ _ _ ij jk c
    rcases le_total i k with ik | ki
    · rw [g.sw i j k, h.sw i j k, g.ro j i k, h.ro j i k]
      exact ord _ _ _ ik kj b
    · rw [g.ro i j k, h.ro i j k, g.ro j k i, h.ro j k i]
      exact ord _ _ _ ki ij b
  · rcases le_total i k with ik | ki
    · rw [g.sw i j k, h.sw i j k]
      exact ord _ _ _ ji ik c
    rcases le_total j k with jk | kj
    · rw [g.ro i j k, h.ro i j k]
      exact ord _ _ _ jk ki a
    · rw [g.ro i j k, h.ro i j k, g.sw j k i, h.sw j k i]
      exact ord _ _ _ kj ji a

private def Reads (s : Bool) (G : Seven) (m : ℕ) : Prop :=
  ∀ i j k : V, i < j → j < k → (s = false ∨ k < 6) →
    G i j k = if m.testBit (pos i j k) then 1 else 0

private theorem noBad {G : Seven} (h : Free G) {s : Bool} {m : ℕ}
    (r : Reads s G m) (q : Q) (good : goodQ s q = true) : badAt m q ≠ true := by
  rcases q with ⟨a,b,c,d⟩
  simp only [goodQ,decide_eq_true_eq] at good
  obtain ⟨ab,bc,cd,h6⟩ := good
  intro bad
  simp only [badAt,Bool.and_eq_true] at bad
  obtain ⟨⟨⟨e1,e2⟩,e3⟩,e4⟩ := bad
  have k := h.noK a b c d
  rw [r a b c ab bc (h6.imp_right (lt_trans cd)), r a b d ab (lt_trans bc cd) h6,
      r a c d (lt_trans ab bc) cd h6, r b c d bc cd h6, e1,e2,e3,e4] at k
  norm_num at k

private theorem existsRead (G : Seven) (h : Free G) :
    ∃ m : ℕ, m < 2^35 ∧ Reads false G m := by
  classical
  let bit (t : ℕ) := let (i,j,k) := tri t; decide (G i j k = 1)
  obtain ⟨m,hm,B⟩ := packBits bit 35
  refine ⟨m,hm,?_⟩
  intro i j k hij hjk _
  obtain ⟨t,u,_⟩ := tri_pos i j k hij hjk
  rw [B _ u]
  simp only [bit,t,decide_eq_true_eq]
  rcases h.bit i j k with z|z <;> simp [z]

private def permOf (p : Fin 5040) : Equiv.Perm V :=
  Equiv.ofBijective (vertex p) (Finite.injective_iff_bijective.mp (perm_inj p))

private theorem reindex {G : Seven} (h : Free G) {s : Bool} {m : ℕ}
    (read : Reads s G m) {r : ℕ} {p : Fin 5040} (wit : reaches s m r p) :
    Reads s (sample G (permOf p).symm) (entry s r) := by
  let e := permOf p
  have ordered : ∀ i j k : V, i < j → j < k → (s = false ∨ k < 6) →
      G i j k = sample (decodeMask (entry s r)) e i j k := by
    intro i j k hij hjk good
    rw [read i j k hij hjk good, wit.2 i j k hij hjk good]
    have hne : ¬(e i = e j ∨ e j = e k ∨ e i = e k) := by
      simp [hij.ne,hjk.ne,(lt_trans hij hjk).ne]
    unfold sample decodeMask
    rw [if_neg hne]
    rfl
  have lim : ∀ i : V, (s = false ∨ i < 6) → (s = false ∨ e.symm i < 6) := by
    intro i hi
    cases s
    · exact Or.inl rfl
    · have six : e 6 = 6 := wit.1 rfl
      right
      have ne : e.symm i ≠ 6 := by
        intro he
        have ee := e.apply_symm_apply i
        rw [he,six] at ee
        exact (hi.resolve_left (by decide)).ne ee.symm
      exact (by decide : ∀ z : Fin 7, z ≠ 6 → z < 6) _ ne
  intro i j k hij hjk hk
  have a := sortedEq (symFree h) (symMask (entry s r) e)
    (fun z => s = false ∨ z < 6) ordered (e.symm i) (e.symm j) (e.symm k)
    (lim i (hk.imp_right (lt_trans (lt_trans hij hjk))))
    (lim j (hk.imp_right (lt_trans hjk))) (lim k hk)
  change G (e.symm i) (e.symm j) (e.symm k) = _
  rw [a]
  simp [sample,decodeMask,hij.ne,hjk.ne,(lt_trans hij hjk).ne]

private theorem reduceSix {G : Seven} (h : Free G) :
    ∃ r : Fin 964, ∃ p : Equiv.Perm V, Reads true (sample G p) (six r.val) := by
  obtain ⟨m,_,read⟩ := existsRead G h
  have hm : m % 2^20 < 1048576 := Nat.mod_lt _ (by decide)
  have read6 : Reads true G (m % 2^20) := by
    intro i j k hij hjk hk
    have small := (tri_pos i j k hij hjk).2.2 (hk.resolve_left (by decide))
    rw [read i j k hij hjk (.inl rfl), Nat.testBit_mod_two_pow]
    simp [small]
  obtain ⟨r,p,w⟩ := resolve (checked6 _ hm) (noBad h read6)
  exact ⟨r,(permOf p).symm,reindex h read6 w⟩

private theorem extendSix {G : Seven} (h : Free G) (r : Fin 964)
    (read : Reads true G (six r.val)) :
    ∃ u : ℕ, u < 32768 ∧ Reads false G (2^20*u + six r.val) := by
  obtain ⟨m,hm,all⟩ := existsRead G h
  refine ⟨m / 2^20, ?_, ?_⟩
  · omega
  intro i j k hij hjk _
  rw [Nat.testBit_two_pow_mul_add _ (six_lt r)]
  have p := (tri_pos i j k hij hjk)
  split
  · rename_i t
    have d := t_dist ⟨pos i j k, p.2.1⟩
    simp only [p.1] at d
    exact read i j k hij hjk (Or.inr (d.2.2.2 t))
  · rename_i t
    rw [all i j k hij hjk (.inl rfl), ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.add_sub_of_le (Nat.le_of_not_gt t)]

private theorem fromSix {G : Seven} (h : Free G) (r : Fin 964)
    (read : Reads true G (six r.val)) :
    ∃ i : Fin 1295600, ∃ p : Equiv.Perm V, sample G p = model i := by
  obtain ⟨u,hu,re⟩ := extendSix h r read
  have hlt : 32768*r.val + u < 31588352 := by omega
  have hc := checked7 _ hlt
  unfold check7 at hc
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mul_add_div (by decide : 32768 > 0),
    Nat.div_eq_of_lt hu, Nat.add_zero] at hc
  obtain ⟨i,p,w⟩ := resolve hc (noBad h re)
  have rr := reindex h re w
  let e := (permOf p).symm
  refine ⟨i,e,?_⟩
  funext a b c
  refine sortedEq (symFree (pullback h e)) (symMask (seven i.val) id) (fun _ => True)
    ?_ a b c trivial trivial trivial
  intro x y z xy yz _
  rw [show sample G e x y z = _ from rr x y z xy yz (.inl rfl)]
  simp [sample,decodeMask,entry,xy.ne,yz.ne,(lt_trans xy yz).ne]

/-- Every labelled tetrahedron-free kernel on seven positions is represented.
This includes kernels obtained by sampling with replacement. -/
theorem catalogueCoverage : ∀ G : Seven, Free G →
    ∃ i : Fin 1295600, ∃ p : Equiv.Perm (Fin 7), sample G p = model i := by
  intro G h
  obtain ⟨r,p,read⟩ := reduceSix h
  obtain ⟨i,q,eq⟩ := fromSix (pullback h p) r read
  exact ⟨i,q.trans p,eq⟩

#print axioms catalogueCoverage

theorem sortedEq' {m n : Nat} (e : Equiv.Perm V) (i j k : V)
    (bits : ∀ a b c : V, a < b → b < c →
       m.testBit (pos a b c) = n.testBit (pos (e a) (e b) (e c))) :
    decodeMask m i j k = sample (decodeMask n) e i j k := by
  refine sortedEq (symMask m id) (symMask n e) (fun _ => True)
    ?_ i j k trivial trivial trivial
  intro a b c ab bc _
  simp [sample,decodeMask,ab.ne,bc.ne,(lt_trans ab bc).ne,bits a b c ab bc]
end
end Tide
