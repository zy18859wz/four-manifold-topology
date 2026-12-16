module

public import Brunnian.Branched.Character

/-!
# The branch and nonbranch meridians as based elements

The branch meridian is computed using the degree of the power map on the
actual seam. Its remaining conjugation can be undone inside the covering
group. The other meridians are lifted from their chosen whiskers. Connected
seams identify them with the actual caps, determining a permutation of the
sheets separately for each component.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched.FullSystem
open Function Set CoverGroups Multiplicative

variable {ι : Type} [DecidableEq ι] {D : LinkData ι} {i : ι} {q : V → V}
    {d : ℕ} [NeZero d] (W : FullSystem D i d q) (b : FreeGroup ι ≃* D.X.π)
    (p : Cover W.F.X D.X)
    (hp : p.f = q)
    (hr : p.π.range = ((character i d).comp b.symm.toMonoidHom).ker)

include hp hr

theorem branch_meridian (hb : MeridianBasis D.X D.u b) :
    ∃ z, Meridian W.F.X (W.F.u none) z ∧ p.π z = b (FreeGroup.of i) ^ d := by
  obtain ⟨C,a,e,hC,ha,he⟩ := hb i
  let l := Emb.ofMap C W.F.X (f := W.F.u none) (by rw [hC]; exact W.F.peripheral none)
  have ht : SmoothCoverOn d (normalPower d) C.pts C.pts := by
    rw [hC]
    exact seam_cover complexSheets W.branch.order
  obtain ⟨φ,hφ⟩ := Induces.exists_of_continuous C C ht.localDiff.smooth.continuousOn ht.maps
  obtain ⟨hi,hidx⟩ := indexTheorem ht hφ
  obtain ⟨c,hc⟩ := covering_generator e hi hidx
  have heq : EqOn (a.f ∘ normalPower d) (p.f ∘ l.f) C.pts := by
    rw [hp,hC]
    intro z hz
    exact (ha ((seam_cover complexSheets W.branch.order).maps hz)).trans
      (W.branch.formula z (Basis.seam_cap hz)).symm
  obtain ⟨g,hg⟩ := ((a.induced.comp hφ).congr heq).conjugate (p.induced.comp l.induced)
  have he' : p.π (l.π (c zGen)) = g * b (FreeGroup.of i) ^ d * g⁻¹ := by
    have h : p.π (l.π (c zGen)) = g * a.π (φ (c zGen)) * g⁻¹ := hg (c zGen)
    rwa [hc,map_pow,he] at h
  have hy : ((character i d).comp b.symm.toMonoidHom) (b (FreeGroup.of i)) = ofAdd 1 := by
    simp
  obtain ⟨u,hu⟩ := conjugate_power hy g
  obtain ⟨x,hx⟩ := (show u.val ∈ p.π.range from hr.symm ▸ u.property)
  refine ⟨x⁻¹ * l.π (c zGen) * (x⁻¹)⁻¹,
    ⟨C,⟨l.f,_,l.emb,l.induced.conj x⁻¹⟩,c,hC,fun _ _ => rfl,rfl⟩,?_⟩
  simp only [map_mul,map_inv,hx,he',← hu]
  group

theorem label_one (hdeg : p.Degree d) (hb : MeridianBasis D.X D.u b)
    (k : {k // k ≠ i}) :
    ∃ σ : Equiv.Perm (ZMod d), ∀ j : ZMod d, ∃ z,
      Meridian W.F.X (W.F.u (some (σ j,k))) z ∧
      p.π z = b (liftedMeridian i d (j,k)).val := by
  obtain ⟨C,a,e,hC,ha,he⟩ := hb k.val
  let χ := (character i d).comp b.symm.toMonoidHom
  have hy : χ (b (FreeGroup.of i)) = ofAdd 1 := by simp [χ]
  have ha' (x : C.π) : χ (a.π x) = 1 := by
    obtain ⟨n,rfl⟩ := cyclic_generated e x
    rw [map_zpow,he,map_zpow]
    simp [χ,character_apply_ne i d k.property]
  obtain ⟨l,hl,hz⟩ := based_family whiskerLift p hdeg hr hy a ha'
  have locate (j : ZMod d) : ∃ r : ZMod d,
      EqOn (l j).f (W.F.u (some (r,k))) seam := by
    have h₁ := ((l j).emb.restrict Subset.rfl
      (fun _ hx => exterior_sub W.F none ((l j).emb.maps hx)))
    rw [hC] at h₁
    refine (W.sheets k).locate W.branch.exterior (D.tubes.emb _).inj
      (hC ▸ C.isConnected) h₁ (IsEmb.incl Basis.seam_cap) ?_
    intro z hzs
    exact (congrFun hp _).symm.trans ((hl.project j (hC.ge hzs)).trans (ha hzs))
  choose r hloc using locate
  have hinj : Injective r := by
    intro j j' h
    by_contra hj
    have hm : (l j).f C.base = (l j').f C.base := by
      rw [hloc j (hC.le C.base.property),hloc j' (hC.le C.base.property),h]
    exact disjoint_left.mp (hl.disjoint hj) ⟨_,C.base.property,rfl⟩
      ⟨_,C.base.property,hm.symm⟩
  let σ := Equiv.ofBijective r ((Nat.bijective_iff_injective_and_card r).mpr ⟨hinj,rfl⟩)
  refine ⟨σ,fun j => ⟨(l j).π (e zGen),⟨C,l j,e,hC,hloc j,rfl⟩,?_⟩⟩
  rw [hz,he,liftedMeridian_val,map_mul,map_mul,map_inv,map_pow]

end Brunnian.Branched.FullSystem
