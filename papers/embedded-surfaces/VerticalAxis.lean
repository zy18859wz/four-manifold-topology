import SeedAxisPath
import VerticalSeed

/-! Fundamental intervals of the two explicit vertical-seed words in actual
rim pushout trees. -/
namespace EmbeddedSurfaces.VerticalSeed
open TauCeti TauCeti.SerreGraph GTree MulAction
open Alexander Amalgam DoubleEmbedding SurgerySpan RecognizedTower
universe u v
local notation "Z" => Multiplicative ℤ
variable {U : Type v} [Group U] {a k : MarkedGroup.{u}} (f : Horizontal U a)
  (C : Subgroup U) (γ : Z ≃* C) (kn : KnotDatum k)
noncomputable abbrev tree := Segment.tree (l f C γ) (j (k := k)) (edge_injective f C γ) (Rim.proj_split k.mark).injective
noncomputable abbrev ed : (tree (k := k) f C γ).E := Segment.baseDart (l f C γ) (j (k := k)) (edge_injective f C γ) (Rim.proj_split k.mark).injective
noncomputable abbrev old := (tree (k := k) f C γ).src (ed (k := k) f C γ)
noncomputable abbrev mid := (tree (k := k) f C γ).tgt (ed (k := k) f C γ)
abbrev lon := J f C γ (kn.longitude,1)
abbrev leftElt (x : U) := L (k := k) f C γ (f.ι x)
abbrev μ := L (k := k) f C γ a.mark.meridian
abbrev amb := Rim.Pushout a.mark k.mark (h f C γ) (f.central _)
abbrev lattice := ((L (k := k) f C γ).comp (l f C γ)).range

theorem edge_stab : stabilizer (amb (k := k) f C γ) (ed (k := k) f C γ) = lattice (k := k) f C γ :=
  Segment.baseDart_stabilizer ..

theorem old_fixed (x : a.carrier) : L (k := k) f C γ x • old (k := k) f C γ = old f C γ :=
  mem_stabilizer_iff.mp (by rw [old,Segment.source_stabilizer]; exact ⟨_,rfl⟩)

theorem mid_fixed : lon f C γ kn • mid (k := k) f C γ = mid (k := k) f C γ :=
  mem_stabilizer_iff.mp (by rw [mid,Segment.target_stabilizer]; exact ⟨_,rfl⟩)

theorem incl_inj : Function.Injective (L (k := k) f C γ) := by
  apply Monoid.PushoutI.of_injective (i := false)
  intro i
  cases i
  · exact edge_injective f C γ
  · exact (Rim.proj_split k.mark).injective

theorem lon_moves : lon f C γ kn • ed (k := k) f C γ ≠ ed (k := k) f C γ := by
  intro he
  obtain ⟨z,hz⟩ := edge_stab f C γ ▸ mem_stabilizer_iff.mpr he
  have hi : Function.Injective (J (k := k) f C γ) := by
    apply Monoid.PushoutI.of_injective (i := true)
    intro i
    cases i
    · exact edge_injective f C γ
    · exact (Rim.proj_split k.mark).injective
  change L f C γ (l f C γ z) = J f C γ (kn.longitude,1) at hz
  rw [edge_identification] at hz
  exact kn.independent 1 one_ne_zero ⟨z.1.toAdd, (congrArg Prod.fst (hi hz)).trans (zpow_one _).symm⟩

theorem old_moves (x : U) (hx : x ∉ C) : leftElt (k := k) f C γ x • ed (k := k) f C γ ≠ ed (k := k) f C γ := by
  intro he
  obtain ⟨z,hz⟩ := edge_stab f C γ ▸ mem_stabilizer_iff.mpr he
  exact hx (old_reflects f C γ x ⟨z,incl_inj f C γ hz⟩)

private theorem double_path {G : Type*} [Group G] (T : GTree G) (e : T.E) (l x y : G)
    (lf : l • T.tgt e = T.tgt e) (lm : l • e ≠ e)
    (xf : x • T.src e = T.src e) (xm : x • e ≠ e)
    (yf : y • T.src e = T.src e) (ym : y • e ≠ e) :
    let H := x * (l * y * l⁻¹)
    T.translationLength H = 4 ∧ T.IsHyperbolic H ∧
    (T.src e ∈ T.axis H ∧ T.tgt e ∈ T.axis H) ∧
    (T.src (x • e) ∈ T.axis H ∧ T.tgt (x • e) ∈ T.axis H) := by
  let d := (T.dart e).toPath
  let p : T.Path (T.src e) (l • T.src e) := d.comp ((smulPath l d.reverse).cast lf rfl)
  have darts : Path.darts T.toSerreGraph p = [e,T.rev (l • e)] := by
    rw [Path.darts_comp,Path.darts_cast,darts_smulPath,Path.darts_reverse]
    simp [d,T.rev_smul]
  have hp : Path.IsReduced T.toSerreGraph p := by
    apply (Path.isReduced_comp_iff ..).mpr
    refine ⟨Path.isReduced_toPath ..,by rw [Path.isReduced_cast,isReduced_smulPath,Path.isReduced_reverse]; exact Path.isReduced_toPath ..,?_⟩
    intro i hi j hj
    simp [d] at hi
    simp [d] at hj
    subst i; subst j
    simpa only [← T.rev_smul] using T.rev_injective.ne lm
  have len : p.length = 2 := by rw [← Path.length_darts _ p,darts]; rfl
  have ne : T.src e ≠ l • T.src e := by
    intro he
    have h := (T.isAcyclic.dist_eq_length hp).trans len
    rw [← he,dist_self] at h
    contradiction
  have fy : (l*y*l⁻¹) • (l • T.src e) = l • T.src e := by rw [mul_smul,inv_smul_smul,mul_smul,yf]
  have result := SeedAxisPath.turned_path T p hp ne xf fy (fun i hi => by
    simp [darts] at hi; subst i; exact xm) (fun i hi => by
      simp [darts] at hi
      subst i
      rw [mul_smul,inv_smul_smul,mul_smul,Ne,smul_left_cancel_iff,← T.rev_smul,T.rev_injective.eq_iff]
      exact ym)
  exact ⟨result.1.trans (by rw [len]),result.2.1,result.2.2 _ (by simp [darts])⟩

/-- Conjugating one of two vertex elements by a translator across the
opposite vertex produces a hyperbolic element on the true two-dart path. -/
theorem product_conjugate_hyperbolic {G : Type*} [Group G] (T : GTree G) (e : T.E) (l x y : G)
    (lf : l • T.tgt e = T.tgt e) (lm : l • e ≠ e)
    (xf : x • T.src e = T.src e) (xm : x • e ≠ e)
    (yf : y • T.src e = T.src e) (ym : y • e ≠ e) :
    T.IsHyperbolic (x * (l * y * l⁻¹)) :=
  (double_path T e l x y lf lm xf xm yf ym).2.1

theorem even_axis (x y : U) (hx : x ∉ C) (hy : y ∉ C) :
    let T := tree (k := k) f C γ
    let e := ed (k := k) f C γ
    let X := leftElt (k := k) f C γ x
    let H := (even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y)
    T.translationLength H = 4 ∧ T.IsHyperbolic H ∧
    (T.src e ∈ T.axis H ∧ T.tgt e ∈ T.axis H) ∧
    (T.src (X • e) ∈ T.axis H ∧ T.tgt (X • e) ∈ T.axis H) := by
  dsimp only
  rw [even_first_word]
  simpa only [mul_assoc] using double_path (tree f C γ) (ed f C γ) (lon f C γ kn)
    (leftElt f C γ x) (leftElt f C γ y) (mid_fixed ..) (lon_moves f C γ kn) (old_fixed ..)
    (old_moves f C γ x hx) (old_fixed ..) (old_moves f C γ y hy)

/-- Compute the intersection in the actual pushout using the marked
character for meridional exponents and the faithful horizontal embedding
for horizontal exponents. -/
theorem old_dart_intersection (x : U)
    (ho : C ⊓ C.map (MulAut.conj x).toMonoidHom = ⊥) :
    stabilizer (amb (k := k) f C γ) (ed (k := k) f C γ) ⊓
      stabilizer (amb (k := k) f C γ) (leftElt (k := k) f C γ x • ed (k := k) f C γ) ≤
        Subgroup.zpowers (μ (k := k) f C γ) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj,edge_stab]
  rintro _ ⟨⟨⟨n,b⟩,rfl⟩,_,⟨⟨m,c⟩,rfl⟩,he⟩
  change (MulAut.conj (L f C γ (f.ι x))) (L f C γ (l f C γ (m,c))) = L (k := k) f C γ (l f C γ (n,b)) at he
  have hc := incl_inj f C γ (show L (k := k) f C γ ((MulAut.conj (f.ι x)) (l f C γ (m,c))) = _ from by
    simpa only [MulAut.conj_apply,map_mul,map_inv] using he)
  have hz (g : U) : a.mark.character (f.ι g) = 1 := Group.Abelianization.commutator_le_ker _ (f.derived g)
  have hm := congrArg a.mark.character hc
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,hz,inv_one,mul_one,one_mul,
    Rim.character_oldEdge a.mark _ _ (hz _),Rim.character_oldEdge a.mark _ _ (hz _)] at hm
  change m = n at hm
  subst m
  have hμ : (MulAut.conj (f.ι x)) a.mark.meridian = a.mark.meridian := by
    rw [MulAut.conj_apply,(f.central _).symm.eq,mul_inv_cancel_right]
  change (MulAut.conj (f.ι x)) (a.mark.meridian ^ n.toAdd * f.ι (w C γ) ^ c.toAdd) =
    a.mark.meridian ^ n.toAdd * f.ι (w C γ) ^ b.toAdd at hc
  rw [map_mul,map_zpow,hμ] at hc
  have hb := mul_left_cancel hc
  have hh : (MulAut.conj x) ((w C γ) ^ c.toAdd) = (w C γ) ^ b.toAdd := f.faithful (by
    simpa only [MulAut.conj_apply,map_mul,map_inv,map_zpow] using hb)
  have hmem (z : Z) : (w C γ) ^ z.toAdd ∈ C := C.zpow_mem (γ (Multiplicative.ofAdd 1)).property _
  have hboth : (w C γ) ^ b.toAdd ∈ C ⊓ C.map (MulAut.conj x).toMonoidHom := ⟨hmem b,_,hmem c,hh⟩
  rw [ho] at hboth
  have htr : (w C γ) ^ b.toAdd = 1 := hboth
  use n.toAdd
  change (L (k := k) f C γ a.mark.meridian)^n.toAdd = L f C γ (a.mark.meridian ^ n.toAdd * f.ι (w C γ) ^ b.toAdd)
  rw [← map_zpow,← map_zpow,htr,map_one,mul_one]

theorem even_axis_kernel (x y : U) (hx : x ∉ C) (hy : y ∉ C)
    (ho : C ⊓ C.map (MulAut.conj x).toMonoidHom = ⊥) :
    let T := tree (k := k) f C γ
    let H := (even f C γ kn).ι (left C.subtype C.subtype x * right C.subtype C.subtype y)
    fixingSubgroup (amb (k := k) f C γ) (T.axis H) = Subgroup.zpowers (μ (k := k) f C γ) := by
  let word := left C.subtype C.subtype x * right C.subtype C.subtype y
  let T := tree (k := k) f C γ
  let e := ed (k := k) f C γ
  have ax := even_axis f C γ kn x y hx hy
  have hm : ProductRecognition.coreMeridian a.mark k.mark (h f C γ) (f.central _) = μ f C γ :=
    ConcreteRimStep.meridian_identification a.mark k.mark f.ι (w C γ) (f.central _)
  have hc := (even f C γ kn).central word
  change Commute (ProductRecognition.coreMeridian _ _ _ _) _ at hc
  rw [hm] at hc
  apply AxisRigidity.kernel_of_two_darts T ax.2.1 hc ⟨_,old_fixed f C γ _⟩ e (leftElt f C γ x • e) _ (old_dart_intersection f C γ x ho)
  intro d hd
  rcases Set.mem_insert_iff.mp hd with rfl|hh
  · exact ax.2.2.1
  · exact (show d = _ from hh) ▸ ax.2.2.2

variable (W : Subgroup U) (η : Z ≃* W) {k₂ : MarkedGroup.{u}} (kn₂ : KnotDatum k₂)

/-- A genuine first longitude cannot lie in any subgroup of the original
horizontal vertex. This follows already in the injected extension model. -/
theorem first_longitude_out : (stable C)⁻¹ ∉ W.map (incl C) := by
  rintro ⟨g,_,h⟩
  let count := OddDouble.extend C (1 : U →* Z) (Multiplicative.ofAdd (1:ℤ)) (fun _ => Commute.all ..)
  have he := congrArg count h
  rw [map_inv] at he
  change OddDouble.extend C _ _ _ (incl C g) = (OddDouble.extend C _ _ _ (stable C))⁻¹ at he
  rw [OddDouble.extend_incl,OddDouble.extend_stable] at he
  exact (by decide : (1:Z) ≠ (Multiplicative.ofAdd (1:ℤ))⁻¹) he

noncomputable abbrev T₂ := tree (k := k₂) (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η)
noncomputable abbrev e₂ := ed (k := k₂) (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η)
noncomputable abbrev ℓ₂ := lon (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η) kn₂
noncomputable abbrev ℓ₁ := leftElt (k := k₂) (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η) (stable C)
noncomputable abbrev oddWord := (odd f C γ kn W η kn₂).ι HNNExtension.t

set_option maxHeartbeats 1000000 in
theorem odd_axis :
    let T := T₂ (k₂ := k₂) f C γ kn W η
    let e := e₂ (k₂ := k₂) f C γ kn W η
    let H := oddWord f C γ kn W η kn₂
    let l₁ := ℓ₁ (k₂ := k₂) f C γ kn W η
    T.translationLength H = 2 ∧ T.IsHyperbolic H ∧
    (T.src e ∈ T.axis H ∧ T.tgt e ∈ T.axis H) ∧
    (T.src (l₁ • e) ∈ T.axis H ∧ T.tgt (l₁ • e) ∈ T.axis H) := by
  let f' := afterFirst f C γ kn
  let C' := W.map (incl C)
  let γ' := secondCoordinate C W η
  let T := T₂ (k₂ := k₂) f C γ kn W η
  let e := e₂ (k₂ := k₂) f C γ kn W η
  let H : amb (k := k₂) f' C' γ' := oddWord f C γ kn W η kn₂
  let lx := ℓ₂ f C γ kn W η kn₂
  let ly := ℓ₁ (k₂ := k₂) f C γ kn W η
  have word : H = lx * ly⁻¹ := by
    change (odd f C γ kn W η kn₂).ι HNNExtension.t = _; rw [odd_first_word]; change _ = _ * (L f' C' γ' (extension f C γ kn (stable C)))⁻¹
    rw [extension_stable]
  let p := ((T.dart e).toPath).reverse
  have hx : lx • T.tgt e = T.tgt e := mid_fixed f' C' γ' kn₂
  have hy : ly⁻¹ • T.src e = T.src e := inv_smul_eq_iff.mpr (old_fixed f' C' γ' _).symm
  have hm : ly⁻¹ • e ≠ e := by
    have h := old_moves (k := k₂) f' C' γ' ((stable C)⁻¹) (first_longitude_out C W)
    simpa only [leftElt,map_inv] using h
  have ne : T.tgt e ≠ T.src e := fun he => Segment.endpoint_orbits_disjoint (l f' C' γ')
    (j (k := k₂)) (edge_injective f' C' γ') (Rim.proj_split k₂.mark).injective 1 (by simpa using he.symm)
  have res := SeedAxisPath.turned_path T p (by rw [Path.isReduced_reverse]; exact Path.isReduced_toPath ..) ne hx hy
    (fun i hi => by simp [p] at hi; subst i; rw [← T.rev_smul,T.rev_injective.ne_iff]; exact lon_moves f' C' γ' kn₂)
    (fun i hi => by simp [p] at hi; subst i; rw [← T.rev_smul,T.rev_injective.ne_iff]; exact hm)
  have basic := res.2.2 (T.rev e) (by simp [p])
  rw [← word] at basic
  have first : T.src e ∈ T.axis H ∧ T.tgt e ∈ T.axis H := by
    exact ⟨(by simpa only [tgt_rev] using basic.1.2),(by simpa only [src_rev] using basic.1.1)⟩
  have trans : T.src (lx • e) ∈ T.axis H ∧ T.tgt (lx • e) ∈ T.axis H := by
    exact ⟨(by simpa only [← T.rev_smul,tgt_rev] using basic.2.2),(by simpa only [← T.rev_smul,src_rev] using basic.2.1)⟩
  have fixed (v : T.V) (hv : v ∈ T.axis H) : H⁻¹ • v ∈ T.axis H :=
    T.inv_smul_mem_axis_iff.mpr hv
  have shear : H⁻¹ * lx = ly := by rw [word,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have finalV (v : T.V) (hv : lx • v ∈ T.axis H) : ly • v ∈ T.axis H := by
    have hh := fixed _ hv
    rwa [← mul_smul,shear] at hh
  change T.translationLength H = 2 ∧ T.IsHyperbolic H ∧ _ ∧ _
  exact ⟨word ▸ res.1.trans (by simp [p]),word ▸ res.2.1,first,
    by rw [T.src_smul]; exact finalV _ (T.src_smul lx e ▸ trans.1),
    by rw [T.tgt_smul]; exact finalV _ (T.tgt_smul lx e ▸ trans.2)⟩

theorem opposite_disjoint (disj : W ⊓ C = ⊥) :
    (W.map (incl C)) ⊓ (W.map (incl C)).map (MulAut.conj (stable C)).toMonoidHom = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  have hle : W.map (incl C) ≤ (incl C).range := by rintro t ⟨x,_,rfl⟩; exact ⟨x,rfl⟩
  have hBoth := (inf_le_inf hle (Subgroup.map_mono hle)) hg
  rw [DoubleEmbedding.vertex_intersection] at hBoth
  obtain ⟨c,hc,he⟩ := hBoth
  obtain ⟨w,hw,rfl⟩ := hg.1
  have inj : Function.Injective (incl C) := by
    apply Monoid.PushoutI.of_injective (i := false)
    intro i; cases i
    · exact Subtype.val_injective
    · exact fun _ _ h => congrArg Prod.fst h
  have hh : w ∈ W ⊓ C := ⟨hw,inj he ▸ hc⟩
  rw [disj] at hh
  change w = 1 at hh
  change incl C w = 1
  rw [hh,map_one]

theorem odd_axis_kernel (disj : W ⊓ C = ⊥) :
    let T := T₂ (k₂ := k₂) f C γ kn W η
    let H := oddWord f C γ kn W η kn₂
    fixingSubgroup _ (T.axis H) = Subgroup.zpowers (μ (k := k₂) (afterFirst f C γ kn) (W.map (incl C)) (secondCoordinate C W η)) := by
  let f' := afterFirst f C γ kn
  let C' := W.map (incl C)
  let γ' := secondCoordinate C W η
  let T := tree (k := k₂) f' C' γ'
  let e := ed (k := k₂) f' C' γ'
  have ax := odd_axis f C γ kn W η kn₂
  have hm : ProductRecognition.coreMeridian _ k₂.mark (h f' C' γ') (f'.central _) = μ (k := k₂) f' C' γ' :=
    ConcreteRimStep.meridian_identification _ k₂.mark f'.ι (w C' γ') (f'.central _)
  have hc := (odd f C γ kn W η kn₂).central HNNExtension.t
  change Commute (ProductRecognition.coreMeridian _ _ _ _) _ at hc
  rw [hm] at hc
  apply AxisRigidity.kernel_of_two_darts T ax.2.1 hc ⟨_,old_fixed f' C' γ' _⟩ e
    (leftElt f' C' γ' (stable C) • e) _ (old_dart_intersection f' C' γ' _ (opposite_disjoint C W disj))
  intro d hd
  rcases Set.mem_insert_iff.mp hd with rfl|hh
  · exact ax.2.2.1
  · exact (show d = _ from hh) ▸ ax.2.2.2

end EmbeddedSurfaces.VerticalSeed
