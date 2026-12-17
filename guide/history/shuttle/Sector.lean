import Couple
import Random
namespace Shuttle
noncomputable section
open Cloth
open scoped Classical
variable {V Y : Type} [Fintype V] [Fintype Y]
structure Row (V Y : Type) where
  U : Y → V → Prop
  f : Y → V → V → Prop
  g : Y → V → V → Prop
def holes (m : Mass V) (n : Mass Y) (P : Row V Y) :=
  av n (fun b => cut m (P.g b) (P.U b))
def miss (m : Mass V) (n : Mass Y) (P : Row V Y) :=
  av n (fun b => gap m (P.f b))
def tot (m : Mass V) (n : Mass Y) (P : Row V Y) := av n (fun b => m.vol (P.U b))
structure Sector (P Q : Row V Y) where
  T : Y → Y → Sets V
  S : Y → Y → Sets V
  H : Y → Y → Y → Prop
  noB : ∀ b d i, ¬(T b d).B i
  noC : ∀ b d i, (T b d).C i → P.U b i → P.U d i → False
  noD : ∀ b d i j, (T b d).A i → (T b d).C j → P.g b i j → P.g d i j → False
  noM : ∀ b y i, (S b y).C i → ¬P.U b i
  noR : ∀ b y i j, (S b y).A i → (S b y).B j → P.f b i j → Q.g y j i → False
  triple : ∀ y b d, H y b d → ∀ i,
        ((T b d).A i → (S b y).A i → (S d y).A i → False) ∧
        ((T b d).C i → (S b y).C i → (S d y).C i → False)

variable (m : Mass V) (n : Mass Y) {P Q : Row V Y} (Z : Sector P Q)
def tax (i : V) := av n (fun b => av n fun d =>
      charge m (Z.T b d) (P.U b) (P.U d) i)
def rebate (y : Y) (i : V) := av n fun b => net m (Z.S b y) (P.U b) (Q.U y) i
def rowLoss := av n fun b => av n fun d => size m (Z.T b d)-1
def rowGain := av n fun y => av n fun b => size m (Z.S b y)-2
def back := rowLoss m n Z + 2*rowGain m n Z
def yRoot (y : Y) := Real.sqrt (gap n (Z.H y))
theorem sameRow :
    rowLoss m n Z ≤ 2*tot m n P - 2*energy m n P.U - av m (tax m n Z) + 2*holes m n P := by
  have s := mon2 n n (fun b d => same m (Z.T b d) (P.U b) (P.U d)
    (P.g b) (P.g d) (Z.noB b d) (Z.noC b d) (Z.noD b d))
  have k : av n (fun b => av n (fun d => av m (charge m (Z.T b d) (P.U b) (P.U d)))) =
      av m (tax m n Z) := by
    unfold tax
    rw [flip m n]
    apply cong; intro b
    exact flip n m _
  have j : av n (fun b => av n fun d => av m fun i => z (P.U b i)*z (P.U d i)) =
      energy m n P.U := convSq m n (fun b i => z (P.U b i))
  simp only [plus,minus,left,const] at s
  unfold rowLoss tot holes
  simp only [plus,minus,left,const]
  rw [j,k] at s
  linarith
theorem mixedRow :
    rowGain m n Z ≤ -tot m n P + av n (fun y => av m (rebate m n Z y)) +
      miss m n P + holes m n Q := by
  have h := mon2 n n (fun y b => mixed m (Z.S b y) (P.U b) (Q.U y)
    (P.f b) (Q.g y) (Z.noM b y) (Z.noR b y))
  have k : ∀ y, av n (fun b => av m (net m (Z.S b y) (P.U b) (Q.U y))) =
      av m (rebate m n Z y) := fun y => flip n m _
  unfold rowGain tot holes miss
  simp only [plus,minus,const,k,←zero_sub] at h ⊢
  linarith
theorem combineRow :
    2*av n (fun y => av m (rebate m n Z y)) - av m (tax m n Z) ≤
      energy m n Q.U + 2*pair n (fun y => m.vol (Q.U y)) (yRoot n Z) := by
  apply couple m n Q.U (rebate m n Z) (tax m n Z) (fun y => gap n (Z.H y))
  · intro i
    apply pos; intro b; apply pos; intro d; unfold charge
    exact mul_nonneg (zn _) (sub_nonneg.mpr (m.ub _))
  · intro y
    apply pos; intro b; apply pos; intro d; exact zn _
  · intro y i h
    unfold rebate
    have e : ∀ b, ¬chosen (Z.S b y) (Q.U y) i := fun _ p => h p.1
    simp only [net,z_no (e _),zero_mul,const]
  · intro y i
    exact averageCost m n Z.T (fun b => Z.S b y) P.U (Q.U y) (Z.H y) i (Z.triple y)
theorem sectorBound :
    back m n Z ≤ -2*energy m n P.U + energy m n Q.U +
       2*pair n (fun y => m.vol (Q.U y)) (yRoot n Z) +
       2*miss m n P + 2*holes m n P + 2*holes m n Q := by
  unfold back
  linarith only [sameRow m n Z,mixedRow m n Z,combineRow m n Z]
#print axioms sectorBound
