import PageSecondHomology
import SeedHomology
import EmbeddedSurfaces.Geometry.SeedBoundaryCircles
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Ordinary integral singular homology of a finite nonempty family of
circles. Splitting off an index uses the two clopen sets in the actual
product, so the finite coordinates retain their geometric component order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function Set Topology CategoryTheory CategoryTheory.Limits TauCeti
namespace EmbeddedSurfaces.Geometry.Seed.CircleCopies
open BoundaryCircles
variable (X : Type) [TopologicalSpace X]

private def block (n : ℕ) : Set (Fin (n+1) × X) := {z | z.1=0}
private def first (n : ℕ) : block X n ≃ₜ X where
  toFun z := z.val.2
  invFun x := ⟨(0,x),rfl⟩
  left_inv z := Subtype.ext (Prod.ext z.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def rest (n : ℕ) : ↥((block X n)ᶜ) ≃ₜ Fin n × X where
  toFun z := (z.val.1.pred z.property,z.val.2)
  invFun v := ⟨(v.1.succ,v.2),Fin.succ_ne_zero _⟩
  left_inv z := Subtype.ext (Prod.ext (Fin.succ_pred _ z.property) rfl)
  right_inv z := Prod.ext (Fin.pred_succ (h:=Fin.succ_ne_zero _) _) rfl
  continuous_toFun := by
    let tag : C(↥((block X n)ᶜ),{i : Fin (n+1) // i≠0}) :=
      ⟨fun z => ⟨z.val.1,z.property⟩,(continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
    have hp : Continuous fun i : {i : Fin (n+1) // i≠0} => i.val.pred i.property := continuous_of_discreteTopology
    exact (hp.comp tag.continuous).prodMk (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_of_discreteTopology (f:=Fin.succ)).comp continuous_fst).prodMk continuous_snd

private def homeology {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (k : ℕ) : Homology k X ≃ₗ[ℤ] Homology k Y :=
  ((integralHomology k).mapIso (TopCat.isoOfHomeo e)).toLinearEquiv

private def isoAdd {M N : ModuleCat ℤ} (e : M ≅ N) : M ≃+ N where
  toFun x := e.hom x
  invFun y := e.inv y
  left_inv := Iso.hom_inv_id_apply e
  right_inv := Iso.inv_hom_id_apply e
  map_add' := e.hom.hom.map_add

private def cons {M : Type} [AddCommGroup M] (n : ℕ) :
    M × (Fin n → M) ≃+ (Fin (n+1) → M) where
  __ := Fin.consEquiv (fun _ => M)
  map_add' x y := funext (Fin.cases rfl (by simp))

private def split (n k : ℕ) :
    Homology k (Fin (n+1) × X) ≃+ Homology k X × Homology k (Fin n × X) := by
  let U:=block X n
  have o : IsClopen U := (isClopen_discrete ({0} : Set (Fin (n+1)))).preimage continuous_fst
  let e:=PageSecondHomology.disjointBiprod o.isOpen o.compl.isOpen (union_compl_self U)
    disjoint_compl_right k
  exact (isoAdd (e.symm ≪≫ ModuleCat.biprodIsoProd _ _)).trans
    ((homeology (first X n) k).toAddEquiv.prodCongr (homeology (rest X n) k).toAddEquiv)

/-- The integral homology of any finite positive number of copies of a
space, retaining the first component and then its successors in order. -/
def family (n k : ℕ) : Homology k (Fin (n+1) × X) ≃+ (Fin (n+1) → Homology k X) :=
  match n with
  | 0 => (homeology (Homeomorph.uniqueProd (Fin 1) X) k).toAddEquiv.trans
      (AddEquiv.funUnique (Fin 1) (Homology k X)).symm
  | n+1 => (split X (n+1) k).trans (((AddEquiv.refl _).prodCongr (family n k)).trans
      (cons (n+1)))

/-- Augmentation in degree zero for a single circle. -/
def zeroClock : Homology 0 Clock ≃ₗ[ℤ] ℤ :=
  (asIso ((TopCat.of Clock).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv

/-- Winding number in degree one for a single circle. -/
def oneClock : Homology 1 Clock ≃ₗ[ℤ] ℤ :=
  (homeology RimIncidence.angleEquiv 1).trans circleWinding

def zeroCopies (n : ℕ) : Homology 0 (Fin (n+1) × Clock) ≃ₗ[ℤ] (Fin (n+1) → ℤ) :=
  ((family Clock n 0).trans (AddEquiv.piCongrRight fun _ => zeroClock.toAddEquiv)).toIntLinearEquiv

def oneCopies (n : ℕ) : Homology 1 (Fin (n+1) × Clock) ≃ₗ[ℤ] (Fin (n+1) → ℤ) :=
  ((family Clock n 1).trans (AddEquiv.piCongrRight fun _ => oneClock.toAddEquiv)).toIntLinearEquiv

end EmbeddedSurfaces.Geometry.Seed.CircleCopies
#print axioms EmbeddedSurfaces.Geometry.Seed.CircleCopies.zeroCopies
#print axioms EmbeddedSurfaces.Geometry.Seed.CircleCopies.oneCopies
