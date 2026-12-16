module

public import Brunnian.Bouquet.WedgePiBall
public import Brunnian.Bouquet.WedgePiParts

/-!
# Collapsing a star of the wedge point

Each coordinate moves in its own sphere and stays at its pole whenever
it starts there. This defines one simultaneous homotopy of the bouquet.
Its last map collapses the open neighborhood where all chord distances
are less than a half.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet.WedgePi
open Set Function Appendix unitInterval FundamentalGroup

variable {n m : ℕ}

def sMove (r : I × Space n m) (i : Fin (m-1)) := collapse (pole (n+1)) (r.1,sp i r.2)
def cMove (r : I × Space n m) (i : Fin m) : Circle :=
  collapse (E := ℂ) (1 : Circle) (r.1,cp i r.2)

theorem sFixed (r : I × Space n m) (i : Fin (m-1)) (h : sp i r.2 = pole (n+1)) :
    sMove r i = pole (n+1) := by rw [sMove,h,collapse_base]

theorem cFixed (r : I × Space n m) (i : Fin m) (h : cp i r.2 = 1) :
    cMove r i = 1 := by
  rw [cMove,h]
  exact collapse_base (E := ℂ) (1 : Circle) _

def clusterMove (r : I × Space n m) : Cluster n m :=
  ⟨sMove r,fun i j hi hj => r.2.val.1.property i j
    (fun e => hi (sFixed r i e)) (fun e => hj (sFixed r j e))⟩

def deformation (n m : ℕ) : C(I × Space n m,Space n m) := by
  have h (r : I × Space n m) : cMove r = (fun _ => 1) ∨
      clusterMove r = clusterBase n m ∧ ∃ i, ∀ j, j ≠ i → cMove r j = 1 := by
    rcases r.2.property with a|⟨a,i,b⟩
    · exact Or.inl (funext fun j => cFixed r j (congrFun a j))
    right
    exact ⟨Subtype.ext (funext fun j => sFixed r j
      (congrArg (fun z : Cluster n m => z.val j) a)),i,fun j e => cFixed r j (b j e)⟩
  have u : Continuous (fun r : I × Space n m => clusterMove r) := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (collapse (pole (n+1))).continuous.comp
      (continuous_fst.prodMk ((sp i).continuous.comp continuous_snd))
  have v : Continuous (fun r : I × Space n m => cMove r) := by
    apply continuous_pi
    intro i
    exact (collapse (E := ℂ) (1 : Circle)).continuous.comp
      (continuous_fst.prodMk ((cp i).continuous.comp continuous_snd))
  exact ⟨fun r => ⟨(clusterMove r,cMove r),h r⟩,(u.prodMk v).subtype_mk _⟩

theorem start (z : Space n m) : deformation n m (0,z) = z :=
  Subtype.ext (Prod.ext (Subtype.ext (funext fun i => collapse_zero (pole (n+1)) (sp i z)))
    (funext fun i => collapse_zero (E := ℂ) (1 : Circle) (cp i z)))

theorem point (t : I) : deformation n m (t,base n m) = base n m :=
  Subtype.ext (Prod.ext (Subtype.ext (funext fun i => sFixed (t,base n m) i rfl))
    (funext fun i => cFixed (t,base n m) i rfl))

theorem keeps (i : Index m) (z : Space n m) (h : z ∈ part n i) :
    deformation n m (1,z) ∈ part n i := by
  apply part_iff.mpr
  intro j u
  apply part_iff.mp h
  cases j with
  | inl j => exact fun e => u (sFixed (1,z) j e)
  | inr j => exact fun e => u (cFixed (1,z) j e)

def star (n m : ℕ) : Set (Space n m) :=
  (⋂ i, {z | ‖(pole (n+1)).val - (sp i z).val‖ < 1/2}) ∩
    ⋂ i, {z | ‖(1:ℂ) - (cp i z).val‖ < 1/2}

theorem open_star (n m : ℕ) : IsOpen (star n m) := by
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.sub (sp i).continuous.subtype_val).norm continuous_const).inter
    (isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const.sub (cp i).continuous.subtype_val).norm continuous_const)

theorem base_star (n m : ℕ) : base n m ∈ star n m := by
  constructor
  · apply mem_iInter.mpr
    intro i
    change ‖(pole (n+1)).val - (pole (n+1)).val‖ < 1/2
    simp
  · apply mem_iInter.mpr
    intro i
    change ‖(1:ℂ) - 1‖ < 1/2
    simp

theorem last (z : Space n m) (h : z ∈ star n m) :
    deformation n m (1,z) = base n m :=
  Subtype.ext (Prod.ext
    (Subtype.ext (funext fun i => collapse_ball (pole (n+1)) (sp i z) (mem_iInter.mp h.1 i)))
    (funext fun i => collapse_ball (E := ℂ) (1 : Circle) (cp i z) (mem_iInter.mp h.2 i)))

theorem summands (hn : 1 ≤ n) (H : Subgroup (FundamentalGroup (Space n m) (base n m)))
    (h : ∀ i (p : Path (base n m) (base n m)), range p ⊆ part n i → cls p ∈ H) :
    ∀ g, g ∈ H :=
  (axes hn m).generated (deformation n m) start point keeps
    (star n m) (open_star n m) (base_star n m) last H h

end Brunnian.Bouquet.WedgePi
