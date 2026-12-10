import EmbeddedSurfaces.Geometry.SeedProductMarking
import EmbeddedSurfaces.Geometry.SeedDiskDual
import EmbeddedSurfaces.Topology.BasedNaturality

/-! Both horizontal inclusions of a marked product have the same based
fundamental-group identification when the lower whisker follows the vertical
interval. The codomain basis is the disk basis of the polynomial solid. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageWords
open ProductMarking RimIncidence
variable {g : ℕ}

private def side (t : unitInterval) : C(Page g,Page g × unitInterval) :=
  ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩

private def slide (r s t : unitInterval) : unitInterval :=
  ⟨(1-r.val)*s.val+r.val*t.val,by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr r.property.2) s.property.1) (mul_nonneg r.property.1 t.property.1)
    · linarith only [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr s.property.2),
        mul_nonneg r.property.1 (sub_nonneg.mpr t.property.2)]⟩

private def sideEquiv (t : unitInterval) : ContinuousMap.HomotopyEquiv (Page g) (Page g × unitInterval) where
  toFun := side t
  invFun := ContinuousMap.fst
  left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨{
    toFun := fun v => (v.2.1,slide v.1 t v.2.2)
    continuous_toFun := by apply Continuous.prodMk (by fun_prop); apply Continuous.subtype_mk; change Continuous (fun v : unitInterval × (Page g × unitInterval) => (1-v.1.val)*t.val+v.1.val*v.2.2.val); fun_prop
    map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by change (1-0)*t.val+0*x.2.val=t.val; ring))
    map_one_left := fun x => Prod.ext rfl (Subtype.ext (by change (1-1)*t.val+1*x.2.val=x.2.val; ring))
  }⟩

variable (E : body g ≃ₜ Page g × unitInterval)
def slice (t : unitInterval) : C(Page g,body g) :=
  (E.symm : C(Page g × unitInterval, body g)).comp (side t)

def vertical : (slice E 0).Homotopy (slice E 1) where
  toFun v := E.symm (v.2,v.1)
  continuous_toFun := E.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left _ := rfl
  map_one_left _ := rfl

def solidMap (x : Page g) (p : body g) (t : unitInterval) (a : Arrow p (slice E t x)) :
    Loops (Page g) x ≃* Loops (body g) p :=
  (loopEquiv (sideEquiv t) x).trans (Based.equivalence E.symm a)

theorem solidMap_apply (x : Page g) (p : body g) (t : unitInterval) (a : Arrow p (slice E t x))
    (w : Loops (Page g) x) : solidMap E x p t a w = mapBasedLoops (slice E t) a w := by
  change mapBasedLoops (x:=(x,t)) (⟨E.symm,E.symm.continuous⟩ : C(Page g × unitInterval, body g)) a (onLoops (side (g:=g) t) x w) = _
  rw [← Based.based_refl (side t) x w]
  let f : C(Page g × unitInterval,body g) := ⟨E.symm,E.symm.continuous⟩
  have h := Based.compose (side (g:=g) t) f (.refl ((side t) x)) a w
  have r : ((Path.Homotopic.Quotient.refl ((side t) x)).map f) = .refl (slice E t x) := rfl
  rw [r] at h
  exact h.trans (congrArg (fun b : Arrow p (slice E t x) => mapBasedLoops (slice E t) b w)
    (Path.Homotopic.Quotient.trans_refl a))

/-- Common basis for the two horizontal pages at an actual point of the
solid off the disks. The lower basing is the upper one followed down the
vertical interval. -/
def basis (x : Page g) (p : DiskDual.cutSet g) (a : Arrow p.val (slice E 1 x)) :
    Loops (Page g) x ≃* FreeGroup (Fin g) :=
  (solidMap E x p.val 1 a).trans (DiskDual.freeBasis p)

theorem both_pages (x : Page g) (p : DiskDual.cutSet g) (a : Arrow p.val (slice E 1 x))
    (w : Loops (Page g) x) :
    DiskDual.diskWord p (mapBasedLoops (slice E 1) a w) = basis E x p a w ∧
    DiskDual.diskWord p (mapBasedLoops (slice E 0)
      (a ▷ (Path.Homotopic.Quotient.mk ((vertical E).evalAt x)).symm) w) = basis E x p a w := by
  have h : DiskDual.diskWord p (mapBasedLoops (slice E 1) a w) = basis E x p a w :=
    congrArg (DiskDual.diskWord p) (solidMap_apply E x p.val 1 a w).symm
  exact ⟨h,(congrArg (DiskDual.diskWord p) (Based.homotopy (vertical E) x a w)).trans h⟩

/-- Projection of the actual solid onto its polygon page is a based equivalence
at every point, including points of the boundary. -/
def projected (p : body g) :
    Loops (body g) p ≃* Loops (Page g) (E p).1 :=
  loopEquiv (E.toHomotopyEquiv.trans (sideEquiv (g:=g) 0).symm) p

theorem projected_apply (p : body g) (w : Loops (body g) p) :
    projected E p w = onLoops (ContinuousMap.fst.comp (E : C(body g,Page g × unitInterval))) p w := rfl

end EmbeddedSurfaces.Geometry.Seed.PageWords
