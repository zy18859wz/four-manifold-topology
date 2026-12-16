module

public import Brunnian.Branched.Meridians

/-!
# The full marked lift

Relabelling a family is performed on all three manifolds and the surgery
diagram without changing any underlying map. This identifies the actual
meridian of each component with its specified Schreier generator.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Function Set CoverGroups

variable {ι : Type} {D : LinkData ι} {i : ι} {q v : V → V} {d : ℕ}

theorem perm_union (a : ι → Region) (e : Equiv.Perm ι) :
    (⋃ j, a (e j)) = ⋃ j, a j := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨j,hj⟩ => ⟨e j,hj⟩,fun ⟨j,hj⟩ => ⟨e.symm j,by rw [e.apply_symm_apply]; exact hj⟩⟩

def perm_data (D : LinkData ι) (e : Equiv.Perm ι) : LinkData ι where
  u := D.u ∘ e
  X := D.X
  O := D.O
  Y := D.Y
  v := D.v ∘ e
  p := D.p
  Xpts := by
    rw [D.Xpts]
    unfold drill
    simp only [comp_apply]
    rw [perm_union (fun j => D.u j '' int4 cap) e]
  Opts := by
    simp only [comp_apply]
    rw [D.Opts,perm_union (fun j => D.u j '' belt) e]
  surgery := by
    refine ⟨D.surgery.old.reindex e.injective,D.tubes.reindex e.injective,?_,
      fun j => D.surgery.seamEq (e j)⟩
    unfold drill
    simp only [comp_apply]
    rw [perm_union (fun j => D.v j '' int4 handle) e,
      perm_union (fun j => D.u j '' int4 cap) e]
    exact D.surgery.outside
  compact := D.compact
  closed := D.closed
  boundary := by
    simp only [comp_apply]
    rw [D.boundary,perm_union (fun j => D.u j '' seam) e]

def perm_labels (σ : {k // k ≠ i} → Equiv.Perm (ZMod d)) : Equiv.Perm (SheetLabel i d) where
  toFun t := (σ t.2 t.1,t.2)
  invFun t := ((σ t.2).symm t.1,t.2)
  left_inv t := by simp
  right_inv t := by simp

def FullSystem.permute (W : FullSystem D i d q) (σ : {k // k ≠ i} → Equiv.Perm (ZMod d)) :
    FullSystem D i d q where
  F := perm_data W.F (Equiv.optionCongr (perm_labels σ))
  branch := W.branch
  sheets k := (W.sheets k).permute (σ k)

variable [DecidableEq ι] [NeZero d] (b : FreeGroup ι ≃* D.X.π)

/-- The based covering homomorphism realizes the actual Schreier basis. -/
theorem identify_basis {M : Four} (p : Cover M D.X)
    (hi : Injective p.π) (hr : p.π.range = ((character i d).comp b.symm.toMonoidHom).ker) :
    ∃ c : SchreierWord i d ≃* M.π, ∀ w, p.π (c w) = b (decode i d w).val := by
  let f := b.symm.toMonoidHom.comp p.π
  let g := f.codRestrict (character i d).ker (fun x =>
    (show p.π x ∈ ((character i d).comp b.symm.toMonoidHom).ker from
      hr ▸ show p.π x ∈ p.π.range from ⟨x,rfl⟩))
  have hg : Bijective g := by
    constructor
    · exact fun _ _ h => hi (b.symm.injective (congrArg Subtype.val h))
    · intro z
      have hz : b z.val ∈ p.π.range := by
        rw [hr,MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
          b.symm_apply_apply]
        exact MonoidHom.mem_ker.mp z.property
      obtain ⟨x,hx⟩ := hz
      refine ⟨x,Subtype.ext ?_⟩
      change b.symm (p.π x) = z.val
      rw [hx,b.symm_apply_apply]
  let e := MulEquiv.ofBijective g hg
  refine ⟨(schreierEquiv i d).trans e.symm,fun w => ?_⟩
  apply b.symm.injective
  rw [b.symm_apply_apply]
  exact congrArg Subtype.val (e.apply_symm_apply (schreierEquiv i d w))

structure Marked (D : LinkData ι) (b : FreeGroup ι ≃* D.X.π) (i : ι) (d : ℕ)
    [NeZero d] (q : V → V) extends FullSystem D i d q where
  p : Cover F.X D.X
  pMap : p.f = q
  degree : p.Degree d
  range : p.π.range = ((character i d).comp b.symm.toMonoidHom).ker
  c : SchreierWord i d ≃* F.X.π
  marked : MeridianBasis F.X F.u c
  project : ∀ w, p.π (c w) = b (decode i d w).val

theorem marked_exists [Finite ι] (H : Inputs) (hb : MeridianBasis D.X D.u b)
    (hE : Diffeomorphic (sphere 4 \ D.u i '' int4 cap) handle)
    (a : CyclicBranched (D.u i) v q d) :
    ∃ W : Marked D b i d q, W.F.u none = v := by
  obtain ⟨W,hW⟩ := full_exists H a
  obtain ⟨p,hp,hdeg⟩ := (W.restricted H.shapes).pointed
  have hr := W.restricted_range b H hb hE p hp hdeg
  have hi := (indexTheorem (SmoothCoverOn.of_cover p hdeg) p.induced).1
  obtain ⟨c,hc⟩ := identify_basis b p hi hr
  choose σ hσ using W.label_one b p hp hr hdeg hb
  let R := W.permute σ
  have hm : MeridianBasis R.F.X R.F.u c := by
    rintro (_|t)
    · obtain ⟨z,hz,he⟩ := W.branch_meridian b p hp hr hb
      have hz' : c (FreeGroup.of none) = z := hi (by rw [hc,decode_none,powerLift_val,map_pow,he])
      rw [← hz'] at hz
      exact hz
    · obtain ⟨z,hz,he⟩ := hσ t.2 t.1
      have hz' : c (FreeGroup.of (some t)) = z := hi (by rw [hc,decode_some,he])
      rw [← hz'] at hz
      exact hz
  exact ⟨⟨R,p,hp,hdeg,hr,c,hm,hc⟩,hW⟩

end Brunnian.Branched
