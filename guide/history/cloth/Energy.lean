import Cloth
import Block
namespace Cloth
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {m : Mass V} {e : ℝ} {A B C : Row m e}
structure Inside (A : Row m e) where
  E : V → V → Prop
  src : ∀ i, out m E i = 1-A.t i
  dst : ∀ i, inc m E i = 1-A.t i
  low : ∀ i j, E i j → A.s i + A.s j ≤ 1+e
def common (I : Inside A) (P : Step A B) : Prop :=
  ∀ i j, I.E i j → ∀ p : V → Prop, (∀ k, P.E i k → p k) → (∀ k, P.E j k → p k) →
    A.s i + A.s j ≤ m.vol p + e
def total (I : Inside A) (J : Inside B) (K : Inside C)
    (P : Step A B) (Q : Step B C) (R : Step C A) :=
  amt m I.E + amt m J.E + amt m K.E + 2*(amt m P.E + amt m Q.E + amt m R.E)
lemma scalar {a b x y e : ℝ} (he : 0 ≤ e) (ua : 1-40*e ≤ a)
    (ub : 1-100*e ≤ b) (va : a ≤ 1) (vb : b ≤ 1) :
    b*b-x*x+(1-y*y) + 2*(a*b + x*(1-y)+104559*e^2 + y*a) +
    2*((1-a)*(1+y+233*e)+(1-b)*(2+55*e)) ≤ 5+256758*e^2 := by
  have v := mul_le_mul (show 1-b ≤ 100*e by linarith)
    (show 1-b ≤ 100*e by linarith) (by linarith) (by linarith)
  have u := mul_le_mul (show 1-a ≤ 40*e by linarith)
    (show 1-b ≤ 100*e by linarith) (by linarith) (by linarith)
  nlinarith only [v,u,sq_nonneg (x+y-1),mul_nonneg he (sub_nonneg.mpr ua),
    mul_nonneg he (sub_nonneg.mpr ub)]

set_option maxHeartbeats 2000000 in
theorem energy (I : Inside A) (J : Inside B) (K : Inside C)
    (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hs : e ≤ 1/110) (X : V → Prop) (h : Shape P Q R X)
    (joint : common J Q) :
    total I J K P Q R ≤ 5 + 256758*e^2 := by
  let U := big A
  let W := fun i => ¬ bad Q R i
  let Y := active R
  have ha : 1-40*e ≤ m.vol U := h.smallA
  have hb : 1-100*e ≤ m.vol W := by unfold W; rw [m.comp]; linarith [h.smallB]
  have eA := minus m I.E U U (fun _ h => h) (by
    intro i j a b ij
    unfold U big at a b
    linarith [I.low i j ij])
  have eB := minus m J.E W X (fun i x => ((h.selectB i).mp x).1) (by
    intro i j a b ij
    have p := h.crossB i a
    have q := h.crossB j b
    have w := joint i j ij (fun t => ¬active R t) p.1 q.1
    rw [m.comp] at w
    linarith [((h.selectB i).mp a).2.2,p.2,q.2])
  have eC := minus m K.E allV Y (fun _ _ => trivial) (by
    intro i j a b ij
    linarith [K.low i j ij,h.crossC i a,h.crossC j b])
  rw [vol_all] at eC
  have eP := bound m P.E U W U W (fun _ _ a b _ => ⟨a,b⟩)
  have eR := bound m R.E allV U Y U (fun _ j _ b f => ⟨⟨j,f,b⟩,b⟩)
  have eQ : trim m Q.E W allV ≤ m.vol X*(1-m.vol Y)+104559*e^2 := by
    have good : ∀ i j, W i → Q.E i j → ¬Y j := fun i j a ij b => a ⟨j,ij,b⟩
    by_cases u : 273*e < 1-m.vol Y
    · have v := bound m Q.E W allV X (fun j => ¬Y j) (by
        intro i j a _ f
        refine ⟨(h.selectB i).mpr ⟨a,?_,u⟩,good i j a f⟩
        rw [Q.src]
        unfold out Mass.vol
        exact Finset.sum_pos' (fun k _ => by split; exact (m.pos k).le; exact le_rfl)
          ⟨j,Finset.mem_univ _,by simpa [f] using m.pos j⟩)
      rw [m.comp] at v
      linarith only [v,sq_nonneg e]
    · have v := by_col m Q.E W allV (fun j => ¬Y j) (a:=1-m.vol Y+110*e)
        (fun i j a _ => good i j a) (by intro j; rw [←Q.dst]; exact h.capC j)
      rw [m.comp] at v
      have d := sub_nonneg.mpr (m.ub Y)
      have w := mul_le_mul (show 1-m.vol Y ≤ 273*e by linarith)
        (show 1-m.vol Y+110*e ≤ 383*e by linarith) (by linarith) (by linarith)
      linarith only [v,w,mul_nonneg (m.nn X) d]
  have a := charge m U (out m I.E) (out m P.E) (inc m R.E) (1+m.vol Y+233*e)
    (by intro i _; rw [I.src,←P.src,←R.dst]; unfold Y; linarith [h.cleanA i])
  have b := charge m W (out m J.E) (out m Q.E) (inc m P.E) (2+55*e) (by
    intro i hi
    have u : bad Q R i := by unfold W at hi; tauto
    rw [J.src,←Q.src,←P.dst]
    linarith [B.tl i,B.su i,h.cleanB i u])
  have p := remove m P.E U W
  have q := remove m Q.E W allV
  have r := remove m R.E allV U
  have i := remove m I.E U U
  have j := remove m J.E W W
  have k := remove m K.E allV allV
  have ie : inc m I.E = out m I.E := funext fun t => (I.dst t).trans (I.src t).symm
  have je : inc m J.E = out m J.E := funext fun t => (J.dst t).trans (J.src t).symm
  rw [ie] at i
  rw [je] at j
  simp only [pay_all] at q r k
  unfold total
  linarith only [i,j,k,p,q,r,a,b,eA,eB,eC,eP,eQ,eR,
    scalar (x:=m.vol X) (y:=m.vol Y) he ha hb (m.ub U) (m.ub W)]

theorem clean_bound (I : Inside A) (J : Inside B) (K : Inside C)
    (P : Step A B) (Q : Step B C) (R : Step C A)
    (he : 0 ≤ e) (hs : e ≤ 1/110) (hd : 2-e ≤ A.G+B.G+C.G)
    (u : common I P) (v : common J Q) (w : common K R) :
    total I J K P Q R ≤ 5+256758*e^2 := by
  rcases rigidity P Q R he hs hd with ⟨X,h⟩|⟨X,h⟩|⟨X,h⟩
  · exact energy I J K P Q R he hs X h v
  · have := energy J K I Q R P he hs X h w
    unfold total at *
    linarith
  · have := energy K I J R P Q he hs X h u
    unfold total at *
    linarith
#print axioms clean_bound
