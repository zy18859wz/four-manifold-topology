module

public import Brunnian.Cyclic.Motion

/-!
# Simultaneous surgery on a submanifold and its ambient manifold

The only extension step is the usual uniqueness of collars along a common
parametrized boundary. The surgery embedding is constructed from the map
on the exteriors. Its action on π₁ is checked using both quotient maps.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Subgroup

/-- Gluing along smooth boundary components. A codimension-zero embedding
of the exteriors that is the identity in the parametrizations on the common
face extends over the two copies of the cap, by adjusting the collar on the
inside. No condition on the fundamental groups is part of this input. -/
def CapExtension : Prop :=
  ∀ {X Y : Four} {v w f : V → V}, IsEmb v cap (int4 X.pts) → IsEmb w cap (int4 Y.pts) →
    IsEmb f (X.pts \ v '' int4 cap) (Y.pts \ w '' int4 cap) →
    (∀ z ∈ seam, f (v z) = w z) →
    ∃ g : V → V, IsEmb g X.pts Y.pts ∧ EqOn g f (X.pts \ v '' int4 cap)

variable {A X B Y : Four} {u v w p r : V → V} {x : A.π}

theorem exterior_map (a : Emb A X) (hu : IsEmb u handle (int4 A.pts)) :
    IsEmb a.f (A.pts \ u '' int4 handle) (X.pts \ (a.f ∘ u) '' int4 handle) := by
  refine a.emb.restrict sdiff_subset ?_
  intro z hz
  refine ⟨a.emb.maps hz.1, ?_⟩
  rintro ⟨y,hy,he⟩
  exact hz.2 ⟨y,hy,a.emb.inj (inside_subset (hu.maps (inside_subset hy))) hz.1 he⟩

theorem surgery_embedding (ext : CapExtension) (F : MotionInputs)
    (a : Emb A X) (s : Surgery A.pts B.pts u v r)
    (t : Surgery X.pts Y.pts (a.f ∘ u) w p) :
    ∃ b : Emb B Y, EqOn (b.f ∘ r) (p ∘ a.f) (A.pts \ u '' int4 handle) := by
  obtain ⟨r',hr',hl,hr⟩ := s.outside.inverse_exists
  let f := p ∘ a.f ∘ r'
  have hf : IsEmb f (B.pts \ v '' int4 cap) (Y.pts \ w '' int4 cap) :=
    t.outside.toIsEmb.comp ((exterior_map a s.emb).comp hr'.toIsEmb)
  have hs (z : V) (hz : z ∈ seam) : u z ∈ A.pts \ u '' int4 handle := by
    refine ⟨inside_subset (s.emb.maps (F.face hz)), ?_⟩
    rintro ⟨q,hq,eq⟩
    have he : q = z := s.emb.inj (inside_subset hq) (F.face hz) eq
    exact (show z ∉ int4 handle from (F.boundary hz).2) (he ▸ hq)
  have hface (z : V) (hz : z ∈ seam) : f (v z) = w z := by
    have eq : r (u z) = v z := CircleSurgery.seamEq s () z hz
    change p (a.f (r' (v z))) = w z
    rw [← eq, hl (hs z hz)]
    exact CircleSurgery.seamEq t () z hz
  obtain ⟨g,hg,he⟩ := ext s.beltTube t.beltTube hf hface
  refine ⟨Emb.ofMap B Y hg, fun z hz => ?_⟩
  change g (r z) = p (a.f z)
  exact (he (s.outside.maps hz)).trans (congrArg (p ∘ a.f) (hl hz))

/-- A singleton version of the van Kampen quotient with marked exterior. -/
theorem surgery_map (P : SurgeryInputs) (h : Surgery A.pts B.pts u v r)
    (hx : Represents A u x) :
    ∃ (D : Four) (i : Emb D A) (j : Emb D B) (q : A.π →* B.π),
      D.pts = A.pts \ u '' int4 handle ∧ i.f = id ∧ j.f = r ∧ Bijective i.π ∧
      Surjective q ∧ q.ker = normalClosure {x} ∧ ∀ z, j.π z = q (i.π z) := by
  simpa only [drill_single, range_const] using
    surgery_quotient P h (fun _ : Unit => x) (fun _ => hx)

theorem surgery_map_away (P : SurgeryInputs) (h : Surgery X.pts Y.pts u w p)
    {y : X.π} (hy : Represents X u y) (a : Emb A X)
    (ha : MapsTo a.f A.pts (X.pts \ u '' int4 handle)) :
    ∃ (q : X.π →* Y.π) (b : Emb A Y), Surjective q ∧ q.ker = normalClosure {y} ∧
      b.f = p ∘ a.f ∧ b.π = q.comp a.π := by
  simpa only [range_const] using surgery_away P h (fun _ : Unit => y) (fun _ => hy) a
    (by rw [drill_single]; exact ha)

section Algebra
variable {G H K L : Type} [Group G] [Group H] [Group K] [Group L]

theorem map_singleton_closure (e : G →* H) {x y : G}
    (h : x ∈ normalClosure {y}) : e x ∈ normalClosure {e y} := by
  have hr := map_normalClosure_le {y} e
  rw [image_singleton] at hr
  exact hr ⟨x,h,rfl⟩

/-- A commuting square in which the vertical arrows are quotients by
corresponding normal closures and the top map is an isomorphism. -/
theorem quotient_square (a : G →* H) (b : K →* L) (f : G →* K) (g : H →* L)
    (ha : Bijective a) (hf : Surjective f) (hg : Surjective g)
    (x : G) (hk : f.ker = normalClosure {x}) (hl : g.ker = normalClosure {a x})
    (w : L) (h : ∀ z, b (f z) = w * g (a z) * w⁻¹) : Bijective b := by
  have inj : Injective b := by
    apply (injective_iff_map_eq_one b).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := hf y
    have hh : g (a z) = 1 := by
      apply (MulAut.conj w).injective
      exact (h z).symm.trans (hy.trans (map_one (MulAut.conj w)).symm)
    have hh' : a z ∈ normalClosure {a x} := hl ▸ (MonoidHom.mem_ker.mpr hh)
    let e := MulEquiv.ofBijective a ha
    have hback := map_singleton_closure e.symm.toMonoidHom hh'
    change e.symm (e z) ∈ normalClosure {e.symm (e x)} at hback
    rw [e.symm_apply_apply,e.symm_apply_apply] at hback
    exact MonoidHom.mem_ker.mp (hk.symm ▸ hback)
  refine ⟨inj, fun z => ?_⟩
  obtain ⟨t,ht⟩ := ((MulAut.conj w).surjective.comp (hg.comp ha.2)) z
  exact ⟨f t, (h t).trans ht⟩

end Algebra

theorem surgery_embedding_iso (P : SurgeryInputs) (ext : CapExtension) (F : MotionInputs)
    (a : Emb A X) (ha : Bijective a.π) (hx : Represents A u x)
    (s : Surgery A.pts B.pts u v r) (t : Surgery X.pts Y.pts (a.f ∘ u) w p) :
    ∃ b : Emb B Y, Bijective b.π := by
  obtain ⟨D,i,j,q,hD,hi,hj,hiπ,hq,hk,hjj⟩ := surgery_map P s hx
  obtain ⟨b,hb⟩ := surgery_embedding ext F a s t
  have hsub : MapsTo (a.comp i).f D.pts (X.pts \ (a.f ∘ u) '' int4 handle) := by
    change MapsTo (a.f ∘ i.f) _ _
    rw [hD,hi,comp_id]
    exact (exterior_map a s.emb).maps
  obtain ⟨Q,k,hQ,hK,hf,hπ⟩ := surgery_map_away P t (hx.map a) (a.comp i) hsub
  have he : EqOn k.f (b.comp j).f D.pts := by
    change EqOn k.f (b.f ∘ j.f) _
    rw [hf,hj,hD]
    change EqOn (p ∘ a.f ∘ i.f) _ _
    rw [hi,comp_id]
    exact hb.symm
  obtain ⟨l,hl⟩ := (k.induced.congr he).conjugate (b.comp j).induced
  refine ⟨b, quotient_square a.π b.π q Q ha hq hQ x hk hK l ?_⟩
  intro z
  obtain ⟨y,rfl⟩ := hiπ.2 z
  rw [← hjj]
  simpa only [Emb.comp_apply, hπ, MonoidHom.comp_apply] using hl y

end Brunnian
