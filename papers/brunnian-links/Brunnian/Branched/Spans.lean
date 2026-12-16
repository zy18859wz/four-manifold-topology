module

public import Brunnian.Branched.Lifts

/-!
# Lifting a spanning system

The disks downstairs can meet their own chosen normal tubes in arbitrary
ways. They are lifted in the open complement of the branch sphere. A
connected-boundary argument identifies the appropriate sheet separately
for each given label upstairs.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set CoverGroups

namespace Branched

variable {A X Y T : Region} {q a g e : V → V} {d : ℕ} {l : ZMod d → V → V}

theorem Lifts.locate (h : Lifts d q A X a l) (p : SmoothCoverOn d q X Y)
    (ha : InjOn a A) (hc : IsConnected T) (hg : IsEmb g T X)
    (he : IsEmb e T A) (hp : EqOn (q ∘ g) (a ∘ e) T) :
    ∃ j, EqOn g (l j ∘ e) T := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨j,z,hz,heq⟩ := (h.full _ (hg.maps hx)).mp ⟨e x,he.maps hx,(hp hx).symm⟩
  have hez := ha hz (he.maps hx)
    ((h.project j hz).symm.trans ((congrArg q heq).trans (hp hx)))
  subst z
  have ht := (h.emb j).comp he
  exact ⟨j,p.unique hc.isPreconnected hg.maps ht.maps hg.smooth.continuousOn
    ht.smooth.continuousOn (fun _ hz => (hp hz).trans (h.project j (he.maps hz)).symm)
    hx heq.symm⟩

/-- The zero section is a continuous image of the connected cap. -/
theorem belt_connected (H : Sources) : IsConnected belt := by
  obtain ⟨K,hK,_⟩ := H.capBody
  let r (x : V) : V := fun j => if 2 ≤ j.val then x j else 0
  have hr : Continuous r := by
    apply continuous_pi
    intro j
    by_cases h : 2 ≤ j.val
    · simpa only [r,ite_eq_left h] using (continuous_apply j : Continuous (fun x : V => x j))
    · simp only [r,ite_eq_right h]
      exact continuous_const
  have eq : r '' cap = belt := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h₀ : r x 0 = 0 := by simp [r]
      have h₁ : r x 1 = 0 := by simp [r]
      refine ⟨⟨fun j hj => by simp [r,show 2 ≤ j.val by omega,hx.1 j hj],?_,?_⟩,h₀,h₁⟩
      · rw [square_normal]
        simp [normalCoord,Complex.normSq_apply,h₀,h₁]
      · rw [← hx.2.2]
        apply Finset.sum_congr rfl
        intro j _
        split
        · next h => simp [r,h.1]
        · rfl
    · intro hz
      refine ⟨z,hz.1,?_⟩
      funext j
      unfold r
      split
      · rfl
      · next h =>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact hz.2.1.symm
        · exact hz.2.2.symm
  rw [← eq,← hK]
  exact K.isConnected.image r hr.continuousOn

end Branched

variable {ι : Type} [DecidableEq ι] {D : LinkData ι}
    {b : FreeGroup ι ≃* D.X.π} {i : ι} {d : ℕ} [NeZero d]

namespace BranchedLink
open Branched

variable (B : BranchedLink D b i d)

theorem sphere_lifts (k : {k // k ≠ i}) (x : V) (hx : x ∈ sphere 4) :
    B.q x ∈ D.L k.val ↔ ∃ j, x ∈ B.Λ.L (j,k) := by
  constructor
  · rintro ⟨z,hz,e⟩
    obtain ⟨j,w,hw,rfl⟩ := (B.tubes.full k x hx).mp ⟨z,hz.1,e⟩
    have h := (D.tubes.emb k.val).inj hz.1 hw (e.trans (B.tubes.formula (j,k) w hw))
    exact ⟨j,z,hz,congrArg (B.Λ.u (j,k)) h⟩
  · rintro ⟨j,z,hz,rfl⟩
    exact ⟨z,hz,(B.tubes.formula (j,k) z hz.1).symm⟩

theorem away (t : SheetLabel i d) :
    IsEmb (B.Λ.u t) cap (sphere 4 \ B.F.u none '' belt) := by
  refine (B.Λ.tubes.emb t).restrict Subset.rfl (fun z hz => ⟨B.Λ.tubes.maps t hz,?_⟩)
  rw [B.same t]
  exact fun h => disjoint_left.mp (B.F.tubes.disjoint (show some t ≠ none by simp))
    ⟨z,hz,rfl⟩ (image_mono (show belt ⊆ cap from fun _ hz => hz.1) h)

/-- Every prescribed lifting of a component is the boundary of one
of the lifts of its chosen spanning ball. -/
theorem disk_sheet (H : Sources) (k : SheetLabel i d) {a : V → V}
    (ha : IsEmb a (disk 3) (sphere 4 \ D.u i '' belt))
    (he : a '' sphere 2 = D.L k.2.val) {l : ZMod d → V → V}
    (hl : Lifts d B.q (disk 3) (sphere 4 \ B.F.u none '' belt) a l) :
    ∃ j, l j '' sphere 2 = B.Λ.L k := by
  obtain ⟨r,hr,_,h⟩ := (ha.on_image (Basis.sphere_disk 2) he).inverse_exists
  have hb := (D.tubes.emb k.2.val).on_image (show belt ⊆ cap from fun _ hz => hz.1)
    (show D.u k.2.val '' belt = D.L k.2.val from rfl)
  have hf := hr.comp hb
  obtain ⟨j,hj⟩ := hl.locate B.model.away ha.inj (belt_connected H)
    ((B.away k).restrict (show belt ⊆ cap from fun _ hz => hz.1)
      (fun _ hz => (B.away k).maps hz.1))
    (hf.toIsEmb.restrict Subset.rfl (fun _ hz => Basis.sphere_disk 2 (hf.maps hz)))
    (fun z hz => (B.tubes.formula k z hz.1).trans (h (hb.maps hz)).symm)
  exact ⟨j,by rw [← hf.image,← image_comp,image_congr hj.symm]; rfl⟩

/-- If all components bound pairwise disjoint smooth disks, so do the
chosen lifts of the components other than the branch sphere. -/
theorem spanned (H : Inputs) (h : Spanned D.L (sphere 4)) : Spanned B.Λ.L (sphere 4) := by
  obtain ⟨a,ha,hdis,he⟩ := h
  have emb (k : {k // k ≠ i}) :
      IsEmb (a k.val) (disk 3) (sphere 4 \ D.u i '' belt) := by
    refine (ha k.val).restrict Subset.rfl (fun z hz => ⟨(ha _).maps hz,?_⟩)
    change a k.val z ∉ D.L i
    rw [← he]
    exact fun h => disjoint_left.mp (hdis k.property) ⟨z,hz,rfl⟩
      (image_mono (Basis.sphere_disk 2) h)
  obtain ⟨_,O,_,hO,_⟩ := cut_tube H.links B.model.lift
  obtain ⟨_,P,_,hP,_⟩ := cut_tube H.links B.model.base
  obtain ⟨T,hT,hsc⟩ := H.ballBody
  have hp : SmoothCoverOn d B.q O.pts P.pts := by rw [hO,hP]; exact B.model.away
  have lift (k : {k // k ≠ i}) :
      ∃ l, Lifts d B.q (disk 3) (sphere 4 \ B.F.u none '' belt) (a k.val) l := by
    rw [← hT,← hO]
    exact simple_family simpleLift hp hsc (by rw [hT,hP]; exact emb k)
  choose l hl using lift
  choose j hj using fun t : SheetLabel i d =>
    B.disk_sheet H.toSources t (emb t.2) (he t.2.val) (hl t.2)
  refine ⟨fun t => l t.2 (j t),fun t => ?_,?_,hj⟩
  · exact ((hl t.2).emb _).restrict Subset.rfl (fun _ hz => (((hl t.2).emb _).maps hz).1)
  · intro t u htu
    by_cases htu' : t.2 = u.2
    · have hne : j t ≠ j u := by
        intro heq
        obtain ⟨z,hz⟩ := (belt_connected H.toSources).nonempty
        have he' : B.Λ.L t = B.Λ.L u := by rw [← hj t,← hj u,heq,htu']
        have hx : B.Λ.u t z ∈ B.Λ.L u := he' ▸ show B.Λ.u t z ∈ B.Λ.L t from ⟨z,hz,rfl⟩
        exact disjoint_left.mp (B.Λ.tubes.disjoint htu) ⟨z,hz.1,rfl⟩
          (image_mono (show belt ⊆ cap from fun _ hz => hz.1) hx)
      simp only [htu']
      exact (hl u.2).disjoint hne
    · refine disjoint_left.mpr ?_
      rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩
      have e := ((hl u.2).project (j u) hw).symm.trans
        ((congrArg B.q eq).trans ((hl t.2).project (j t) hz))
      exact disjoint_left.mp (hdis (Subtype.val_injective.ne htu')) ⟨z,hz,rfl⟩ ⟨w,hw,e⟩

end BranchedLink
end Brunnian
