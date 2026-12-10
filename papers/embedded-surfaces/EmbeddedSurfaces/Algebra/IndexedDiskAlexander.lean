import EmbeddedSurfaces.Algebra.DiskIndex
import EmbeddedSurfaces.Algebra.PositiveAbelianization
import EmbeddedSurfaces.Algebra.AlexanderSplitting
import EmbeddedSurfaces.Algebra.CharacterEquiv
import EmbeddedSurfaces.Topology.GluingCoordinates

/-! The signed Laurent module of a finite indexed meridian amalgam. The
coordinates are indexed by the original factors and include every one once. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.IndexedDiskAlexander
open Alexander Monoid Amalgam
local notation "Z" => Multiplicative ℤ
local notation "Λ" => LaurentPolynomial ℤ
variable {I : Type} {K : I → Type} [∀ j, Group (K j)] (a : ∀ j, Marking (K j))
private abbrev edge (i : I) := powers (a i)

def fullMark : Marking (PushoutI (edge a)) where
  meridian := PushoutI.base (edge a) (.ofAdd 1)
  character := PushoutI.lift (fun i => (a i).character) (MonoidHom.id Z) (fun i => MonoidHom.ext (character_powers (a i)))
  positive := PushoutI.lift_base ..

theorem full_generated (hg : ∀ i, PositiveAbelianization.Generated (a i)) :
    PositiveAbelianization.Generated (fullMark a) := by
  let M := fullMark a
  let f := Group.Abelianization.of.comp ((powers M).comp M.character)
  have h : f = Group.Abelianization.of := by
    apply PushoutI.hom_ext
    · intro i; apply MonoidHom.ext; intro x
      let j := PushoutI.of (φ := edge a) i
      have hm : j (a i).meridian = M.meridian := by
        change j (a i).meridian = PushoutI.base _ (.ofAdd 1)
        simpa [j,edge] using PushoutI.of_apply_eq_base (edge a) i (.ofAdd 1)
      have hχ : M.character (j x) = (a i).character x := by simp [M,j,fullMark]
      change Group.Abelianization.of (M.meridian ^ (M.character (j x)).toAdd) = Group.Abelianization.of (j x)
      rw [hχ,← hm,← map_zpow]
      exact (congrArg (Group.Abelianization.map j) (hg i x))
    · apply MonoidHom.ext; intro z
      change Group.Abelianization.of (M.meridian ^ (M.character (PushoutI.base (edge a) z)).toAdd) = Group.Abelianization.of (PushoutI.base (edge a) z)
      have ev : M.character (PushoutI.base (edge a) z) = z := by simp [M,fullMark]
      rw [ev]; apply congrArg Group.Abelianization.of
      change (PushoutI.base (edge a) (.ofAdd 1)) ^ z.toAdd = _
      rw [← map_zpow]; exact congrArg _ (MonoidHom.apply_mint _ (MonoidHom.id Z) z).symm
  exact DFunLike.congr_fun h

abbrev mark (l : List I) : Marking (DiskIndex.Ambient (edge a) l) :=
  fullMark (fun j : {j // j ∈ l} => a j.val)

private theorem centralPowers (l : List I) (n : Z) : powers (mark a l) n = DiskIndex.base (edge a) l n := by
  change (DiskIndex.base (edge a) l (.ofAdd 1)) ^ n.toAdd = _
  rw [←map_zpow]; exact congrArg _ (MonoidHom.apply_mint _ (MonoidHom.id Z) n).symm

private def add (l : List I) (i : I) (hi : i ∉ l) :
    Disk.Pushout (mark a l) (a i) ≃* DiskIndex.Ambient (edge a) (l++[i]) :=
  (diagramEquiv _ _ (DiskIndex.base (edge a) l) (edge a i) (MulEquiv.refl _) (MulEquiv.refl _)
    (MulEquiv.refl _) (centralPowers a l) (fun _ => rfl)).trans (DiskIndex.attach (edge a) l i hi)

private theorem add_mark (l : List I) (i : I) (hi : i ∉ l) :
    add a l i hi (Disk.marking (mark a l) (a i)).meridian = (mark a (l++[i])).meridian := by
  let m := mark a l
  have left (x) : add a l i hi (Amalgam.left (powers m) (edge a i) x) =
      DiskIndex.attach (edge a) l i hi (Amalgam.left _ _ x) := by
    unfold add diagramEquiv congrMap
    simp [m,edge]
  exact (left m.meridian).trans (DiskIndex.attach_left_base (edge a) l i hi (.ofAdd 1))

private def addModule (hg : ∀ i, PositiveAbelianization.Generated (a i)) (l : List I) (i : I) (hi : i ∉ l) :
    Carrier (mark a (l++[i])) ≃ₗ[Λ] Carrier (mark a l) × Carrier (a i) := by
  let e := add a l i hi
  let d := Disk.marking (mark a l) (a i)
  let b := mark a (l++[i])
  have gen : PositiveAbelianization.Generated d := PositiveAbelianization.disk
    (full_generated (fun j : {j // j ∈ l} => a j.val) (fun j => hg j.val)) (hg i)
  have eqn : b.character.comp e.toMonoidHom = d.character := PositiveAbelianization.unique_character gen _
    ((congrArg b.character (add_mark a l i hi)).trans b.positive)
  exact (equivOfCharacterIso d b e (DFunLike.congr_fun eqn)).symm.trans (Disk.diagram (mark a l) (a i)).moduleEquiv

private abbrev Components (l : List I) := (j : {i // i ∈ l}) → Carrier (a j.val)
private def consComponents (l : List I) (i : I) (hi : i ∉ l) :
    (Components a l × Carrier (a i)) ≃ₗ[Λ] Components a (l++[i]) := by
  classical
  refine LinearEquiv.symm { toFun := fun x => (fun j => x ⟨j.val,List.mem_append_left _ j.property⟩,x ⟨i,by simp⟩)
                            invFun := fun x j => if h : j.val=i then
                              cast (congrArg (fun j => Carrier (a j)) h.symm) x.2
                              else x.1 ⟨j.val,by simpa [List.mem_append,h] using j.property⟩
                            map_add' := fun _ _ => rfl
                            map_smul' := fun _ _ => rfl
                            left_inv := ?_
                            right_inv := ?_ }
  · intro x; funext ⟨j,hj⟩; by_cases h : j=i
    · subst j; simp
    · simp [h]
  · intro x; apply Prod.ext
    · funext j; have hn : j.val ≠ i := fun h => hi (h ▸ j.property); simp [hn]
    · simp

private def partialModule (hg : ∀ i, PositiveAbelianization.Generated (a i)) (l : List I) (h : l.Nodup) :
    Carrier (mark a l) ≃ₗ[Λ] Components a l := by
  induction l using List.reverseRecOn with
  | nil =>
    let M := mark a []
    have hi : Function.Injective M.character := by
      intro x y eqn; obtain ⟨x,rfl⟩ := (DiskIndex.empty (edge a)).surjective x
      obtain ⟨y,rfl⟩ := (DiskIndex.empty (edge a)).surjective y
      have ev (z : Z) : M.character (DiskIndex.empty (edge a) z) = z := by simp [M,fullMark,DiskIndex.empty_apply,DiskIndex.base]
      rw [ev,ev] at eqn; rw [eqn]
    letI : Subsingleton (Carrier M) := ⟨fun x y => by
      obtain ⟨x,rfl⟩ := ofKernel_surjective M x; obtain ⟨y,rfl⟩ := ofKernel_surjective M y
      exact congrArg (ofKernel M) (Subtype.ext (hi (x.property.trans y.property.symm)))⟩
    letI : IsEmpty {j : I // j ∈ ([] : List I)} := ⟨fun j => List.not_mem_nil j.property⟩
    exact LinearEquiv.ofSubsingleton _ _
  | append_singleton l i ih =>
    obtain ⟨hl,_,hd⟩ := List.nodup_append.mp h
    have hi : i ∉ l := fun he => hd i he i (by simp) rfl
    exact (addModule a hg l i hi).trans (((ih hl).prodCongr (LinearEquiv.refl Λ _)).trans (consComponents a l i hi))

section Finite
variable {g : ℕ} {G : Fin g → Type} [∀ j, Group (G j)] (b : ∀ j, Marking (G j))
def fullModule (hg : ∀ j, PositiveAbelianization.Generated (b j)) :
    Carrier (fullMark b) ≃ₗ[Λ] ((j : Fin g) → Carrier (b j)) := by
  let l := List.finRange g
  let e := DiskIndex.all (edge b)
  let c := mark b l
  have eqn : (fullMark b).character.comp e.toMonoidHom = c.character :=
    PositiveAbelianization.unique_character
      (full_generated (fun j : {j // j ∈ l} => b j.val) (fun j => hg j.val)) _
      ((congrArg (fullMark b).character (DiskIndex.all_base (edge b) (.ofAdd 1))).trans (fullMark b).positive)
  let last : Components b l ≃ₗ[Λ] ((j : Fin g) → Carrier (b j)) :=
    { toFun := fun f j => f ⟨j,List.mem_finRange j⟩
      invFun := fun f j => f j.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (equivOfCharacterIso c _ e (DFunLike.congr_fun eqn)).symm.trans ((partialModule b hg l (List.nodup_finRange g)).trans last)
end Finite
end EmbeddedSurfaces.IndexedDiskAlexander
