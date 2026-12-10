import EmbeddedSurfaces.Topology.RimIncidence
import EmbeddedSurfaces.Topology.DoubleOverlap
import EmbeddedSurfaces.Algebra.HNNLongitude

/-! Cutting along a circle. The annulus side of the two-overlap
van Kampen diagram can be eliminated because both banks carry its
fundamental group isomorphically. -/
noncomputable section
open Function OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.AnnularHNN
open RimIncidence HNNLongitude
variable {X : Type} [TopologicalSpace X] (P : StarCover Unit Bool X) (base : P.preferred=false)
variable (iso : ∀ j, Bijective (P.right () j)) (w : P.SideGroup () ≃* Zc)
private def bankMap (j : Bool) : Zc →* P.CenterGroup :=
  (P.left () j).comp ((MulEquiv.ofBijective _ (iso j)).symm.toMonoidHom.comp w.symm.toMonoidHom)

private theorem bank_calc (j : Bool) (x : P.OverlapGroup () j) :
    bankMap P iso w j (w (P.right () j x))=P.left () j x := by
  let i := MulEquiv.ofBijective (P.right () j) (iso j)
  change P.left () j (i.symm (w.symm (w (i x))))=_
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply]

private theorem bank_relation (j : Bool) (x : Zc) :
    P.fromU (bankMap P iso w j x) = MulAut.conj (P.stableLetter () j) (P.fromV () (w.symm x)) := by
  obtain ⟨v,rfl⟩ := w.surjective x
  obtain ⟨v,rfl⟩ := (iso j).2 v
  rw [bank_calc,MulEquiv.symm_apply_apply]
  exact P.compat () j v

variable (essential : Injective (P.fromV ()))
include essential in
private theorem bank_inj (j : Bool) : Injective (bankMap P iso w j) := by
  intro x y h
  have t := congrArg P.fromU h
  rw [bank_relation,bank_relation] at t
  exact w.symm.injective (essential ((MulAut.conj _).injective t))

include essential in
private def bankEquiv (j : Bool) : Zc ≃* Subgroup.zpowers (bankMap P iso w j (.ofAdd 1)) := by
  let f := bankMap P iso w j
  let m := f (.ofAdd 1)
  have eqn (n : Zc) : f n=m^n.toAdd := MonoidHom.apply_mint _ f n
  let e : Zc →* Subgroup.zpowers m := f.codRestrict _ (fun n => ⟨n.toAdd,(eqn n).symm⟩)
  exact MulEquiv.ofBijective e ⟨fun x y h => bank_inj P iso w essential j (congrArg Subtype.val h),
    fun ⟨x,n,hn⟩ => ⟨.ofAdd n,Subtype.ext ((eqn _).trans hn)⟩⟩

include essential in
/-- The two based peripheral elements in the actual cut-open group. -/
def cut : Cut P.CenterGroup where
  plus := bankMap P iso w false (.ofAdd 1)
  minus := bankMap P iso w true (.ofAdd 1)
  glue := (bankEquiv P iso w essential false).symm.trans (bankEquiv P iso w essential true)
  orientation := by
    let e := bankEquiv P iso w essential false
    change bankMap P iso w true (e.symm (e (.ofAdd 1)))=_
    rw [MulEquiv.symm_apply_apply]

local notation "C" => cut P iso w essential
local notation "H" => (C).extension
local notation "t" => P.stableLetter () true
include base in
private theorem triv : P.stableLetter () false=1 := base ▸ P.stableLetter_preferred ()

include base in
private theorem preferred_bank (n : Zc) : P.fromU (bankMap P iso w false n)=P.fromV () (w.symm n) := by
  rw [bank_relation,triv P base,map_one]; rfl

include base in
private theorem conjugate (n : Zc) : MulAut.conj t (P.fromU (bankMap P iso w false n))=
    P.fromU (bankMap P iso w true n) := by rw [preferred_bank P base,bank_relation]

include base in
private def backward : H →* Loops X P.basepoint := HNNExtension.lift P.fromU t (by
  intro z
  obtain ⟨a,rfl⟩ := (bankEquiv P iso w essential false).surjective z
  have rel := conjugate P base iso w a
  change t * P.fromU (bankMap P iso w false a) * t⁻¹=P.fromU (bankMap P iso w true a) at rel
  let e := bankEquiv P iso w essential false
  change t * P.fromU (bankMap P iso w false a) = P.fromU (bankMap P iso w true (e.symm (e a))) * t
  rw [MulEquiv.symm_apply_apply,←rel]; group)

private def side : P.SideGroup () →* H :=
  HNNExtension.of.comp ((bankMap P iso w false).comp w.toMonoidHom)

include base in
private theorem cover_compatible : P.Compatible (HNNExtension.of (φ:=(C).glue))
    (fun _ => side P iso w essential) (fun _ j => if j then HNNExtension.t else 1) := by
  constructor
  · intro _; rw [base]; rfl
  · rintro ⟨⟩ j x
    rw [←bank_calc P iso w j x]
    let n := w (P.right () j x)
    cases j with
    | false => simp [side]
    | true =>
      let e := bankEquiv P iso w essential false
      have v := HNNExtension.equiv_eq_conj (φ:=(C).glue) (e n)
      change HNNExtension.of (φ:=(C).glue) (bankMap P iso w true (e.symm (e n))) = _ at v
      rw [MulEquiv.symm_apply_apply] at v
      exact v

private def forward := (P.mapping (cover_compatible P base iso w essential)).choose

private theorem on_vertex (x : P.CenterGroup) :
    forward P base iso w essential (P.fromU x)=HNNExtension.of (φ:=(C).glue) x :=
  DFunLike.congr_fun (P.mapping (cover_compatible P base iso w essential)).choose_spec.1.1 x

private theorem on_letter (j : Bool) : forward P base iso w essential (P.stableLetter () j)=
    (if j then (HNNExtension.t : H) else 1) :=
  (P.mapping (cover_compatible P base iso w essential)).choose_spec.1.2.2 () j

/-- A based HNN presentation of the actual uncut space. -/
def presentation : Loops X P.basepoint ≃* H := by
  let F := forward P base iso w essential
  let B := backward P base iso w essential
  have left : B.comp F=MonoidHom.id _ := by
    apply P.unique_lift
    · ext x
      change B (F (P.fromU x))=P.fromU x
      rw [on_vertex]; exact HNNExtension.lift_of ..
    · rintro ⟨⟩; ext x
      change B (F (P.fromV () x))=P.fromV () x
      have eqn := preferred_bank P base iso w (w x)
      rw [MulEquiv.symm_apply_apply] at eqn
      rw [←eqn,on_vertex]; exact HNNExtension.lift_of ..
    · rintro ⟨⟩ j
      change B (F (P.stableLetter () j))=P.stableLetter () j
      rw [on_letter]; cases j with
      | false => simp [triv P base]
      | true => exact HNNExtension.lift_t ..
  have right : F.comp B=MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · ext x
      change F (B (HNNExtension.of x))=_
      rw [show B (HNNExtension.of x)=P.fromU x from HNNExtension.lift_of ..,on_vertex]; rfl
    · change F (B HNNExtension.t)=_
      rw [show B HNNExtension.t=t from HNNExtension.lift_t ..,on_letter]; rfl
  exact {F with invFun := B,left_inv := DFunLike.congr_fun left,right_inv := DFunLike.congr_fun right}

theorem presentation_vertex (x : P.CenterGroup) :
    presentation P base iso w essential (P.fromU x)=HNNExtension.of x := on_vertex P base iso w essential x
theorem presentation_letter :
    presentation P base iso w essential t=HNNExtension.t := on_letter P base iso w essential true

include base in
theorem positive_boundary :
    P.fromU (cut P iso w essential).plus=P.fromV () (w.symm (.ofAdd 1)) :=
  preferred_bank P base iso w _

end EmbeddedSurfaces.AnnularHNN
#print axioms EmbeddedSurfaces.AnnularHNN.presentation
#print axioms EmbeddedSurfaces.AnnularHNN.presentation_vertex
#print axioms EmbeddedSurfaces.AnnularHNN.presentation_letter
