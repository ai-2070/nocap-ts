/-
**The proof checker is sound.** When `checkProof` accepts a proof, the goal is
true for all values of the variables in scope that make the hypotheses true.
-/
import TsProof.Check
import TsProof.Program
namespace TsProof
variable {p : Prog}

/-! ### Normal forms -/

theorem nfS_ok (hp : p.Tidy) {scope : List String} {rs : Rules} {t t' : Term} {env : Env} {st st' : St} (h : nfS p scope rs t env st = some (t', st'))
    (hr : RulesFree (· ∈ scope) rs) (hf : FreeIn (EnvF env (· ∈ scope)) t) :
    FreeIn (· ∈ scope) t' ∧ ∀ ρ δ, ClE ρ → ClE δ → RulesOK p.sem ρ rs → FreeIn (EnvS p.sem env δ ρ) t → Le p.sem (tr [] δ t) (tr [] ρ t') := by
  unfold nfS at h
  split at h
  · next t1 st1 hn =>
    cases h
    obtain ⟨h1, _, h2⟩ := norm_ok (cf := ⟨p, scope⟩) hp _ hn hr (fun x hx => .inl hx) hf
    exact ⟨h1, h2⟩
  · cases h

theorem nfS_nil (hp : p.Tidy) {scope : List String} {rs : Rules} {t t' : Term} {st st' : St} (h : nfS p scope rs t [] st = some (t', st'))
    (hr : RulesFree (· ∈ scope) rs) (hf : FreeIn (· ∈ scope) t) :
    FreeIn (· ∈ scope) t' ∧ ∀ ρ, ClE ρ → RulesOK p.sem ρ rs → Le p.sem (tr [] ρ t) (tr [] ρ t') := by
  obtain ⟨h1, h2⟩ := nfS_ok hp h hr hf
  exact ⟨h1, fun ρ hρ hr => h2 ρ ρ hρ hρ hr (hf.mono (fun x _ => Le.refl (hρ x)) _)⟩

theorem nf_ok (hp : p.Tidy) {scope : List String} {rs : Rules} {t t' : Term} {fuel fuel' : Nat} (h : nf p scope rs t fuel = some (t', fuel'))
    (hr : RulesFree (· ∈ scope) rs) (hf : FreeIn (· ∈ scope) t) :
    FreeIn (· ∈ scope) t' ∧ ∀ ρ, ClE ρ → RulesOK p.sem ρ rs → Le p.sem (tr [] ρ t) (tr [] ρ t') := by
  unfold nf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨t1, st1⟩, h, e⟩ := h
  cases e
  exact nfS_nil hp h hr hf

/-! ### Hypotheses -/

/-- True whenever the hypotheses are. -/
def Fine (p : Prog) (A : String → Prop) (H : (String → C) → Prop) (t : Term) : Prop := FreeIn A t ∧ ∀ ρ, ClE ρ → H ρ → Tru p.sem ρ t
def FineR (p : Prog) (A : String → Prop) (H : (String → C) → Prop) (rs : Rules) : Prop := RulesFree A rs ∧ ∀ ρ, ClE ρ → H ρ → RulesOK p.sem ρ rs
def FineO (p : Prog) (A : String → Prop) (H : (String → C) → Prop) : Option Term → Prop
  | some t => Fine p A H t
  | none => True

section
variable {A : String → Prop} {H : (String → C) → Prop}

theorem rulesFrom_fine {facts : List (Option Term)} (h : ∀ f ∈ facts, FineO p A H f) : FineR p A H (rulesFrom facts) := by
  have : ∀ (facts : List (Option Term)) (acc : Rules), (∀ f ∈ facts, FineO p A H f) → FineR p A H acc →
      FineR p A H (facts.foldl (fun rs f => match f with
        | some t => rulesFromFact t ++ rs
        | none => rs) acc) := by
    intro facts
    induction facts with
    | nil => intro _ _ h; exact h
    | cons f facts ih =>
      intro acc h ha
      refine ih _ (fun g hg => h g (List.mem_cons_of_mem _ hg)) ?_
      have hf := h f (by simp)
      cases f with
      | none => exact ha
      | some t =>
        exact ⟨(rulesFromFact_free hf.1).append ha.1, fun ρ hρ hH => (rulesFromFact_ok hρ (hf.2 ρ hρ hH)).append (ha.2 ρ hρ hH)⟩
  exact this facts [] h ⟨fun _ h => by (cases h), fun _ _ _ _ h => by (cases h)⟩

theorem sweep_fine (hp : p.Tidy) {scope : List String} : {todo : List (Option Term × Term)} → {done r : List (Option Term)} → {fuel fuel' : Nat} → {ch : Bool} →
    sweep p scope done todo fuel = some (r, ch, fuel') → (∀ f ∈ done, FineO p (· ∈ scope) H f) → (∀ q ∈ todo, FineO p (· ∈ scope) H q.1 ∧ Fine p (· ∈ scope) H q.2) →
    ∀ f ∈ r, FineO p (· ∈ scope) H f
  | [], done, r, _, _, _, h, hd, _ => by simp only [sweep] at h; cases h; exact hd
  | (old, hy) :: rest, done, r, fuel, fuel', ch, h, hd, ht => by
    simp only [sweep] at h
    split at h
    · cases h
    · next t fuel1 hn =>
      split at h
      · cases h
      · next r1 ch1 fuel2 hs =>
        cases h
        have hrs : FineR p (· ∈ scope) H (rulesFrom (done ++ rest.map (·.1))) := rulesFrom_fine fun f hf => by
          rcases List.mem_append.1 hf with hf | hf
          · exact hd f hf
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hf
            exact (ht q (List.mem_cons_of_mem _ hq)).1
        have h0 := ht (old, hy) (by simp)
        obtain ⟨n1, n2⟩ := nf_ok hp hn hrs.1 h0.2.1
        have hft : Fine p (· ∈ scope) H t := ⟨n1, fun ρ hρ hH => (n2 ρ hρ (hrs.2 ρ hρ hH)).bool (h0.2.2 ρ hρ hH)⟩
        refine sweep_fine hp hs (fun f hf => ?_) fun q hq => ht q (List.mem_cons_of_mem _ hq)
        rcases List.mem_append.1 hf with hf | hf
        · exact hd f hf
        · simp only [List.mem_singleton] at hf
          subst hf
          have hb : ∀ b : Bool, FineO p (· ∈ scope) H (if b then old else some t) := by
            intro b; cases b
            · exact hft
            · exact h0.1
          exact hb _

theorem sweeps_fine (hp : p.Tidy) {scope : List String} {hyps : List Term} (hh : ∀ t ∈ hyps, Fine p (· ∈ scope) H t) :
    (n : Nat) → {facts r : List (Option Term)} → {fuel fuel' : Nat} → sweeps p scope hyps n facts fuel = some (r, fuel') → (∀ f ∈ facts, FineO p (· ∈ scope) H f) →
    ∀ f ∈ r, FineO p (· ∈ scope) H f
  | 0, _, _, _, _, h, hf => by simp only [sweeps] at h; cases h; exact hf
  | n + 1, facts, r, fuel, fuel', h, hf => by
    simp only [sweeps] at h
    split at h
    · cases h
    · next facts1 ch fuel1 hs =>
      have := sweep_fine hp hs (by simp) fun q hq => ⟨hf _ (List.of_mem_zip hq).1, hh _ (List.of_mem_zip hq).2⟩
      split at h
      · exact sweeps_fine hp hh n h this
      · cases h; exact this
end

/-- The hypotheses are true. -/
def HypsT (p : Prog) (c : Ctx) (ρ : String → C) : Prop := ∀ h ∈ c.hyps, Tru p.sem ρ h.2

/-- Everything in a context is about the variables in scope. -/
structure CtxOK (c : Ctx) : Prop where
  hyps : ∀ h ∈ c.hyps, FreeIn (· ∈ c.names) h.2
  goal : FreeIn (· ∈ c.names) c.goal
  len : c.same.length = c.small.length

theorem rulesOf_fine (hp : p.Tidy) {E : PEnv} (hE : E.prog = p) {c : Ctx} (hc : CtxOK c) {fuel : Nat} {r : RuleSet} (h : rulesOf E c fuel = some r) :
    FineR p (· ∈ c.names) (HypsT p c) r.rules ∧ ∀ t ∈ r.facts, Fine p (· ∈ c.names) (HypsT p c) t := by
  unfold rulesOf at h
  simp only [hE] at h
  split at h
  · cases h
  · next facts fuel1 hs =>
    cases h
    have hh : ∀ t ∈ c.hyps.map (·.2), Fine p (· ∈ c.names) (HypsT p c) t := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ht
      exact ⟨hc.hyps q hq, fun ρ _ hH => hH q hq⟩
    have hf := sweeps_fine (H := HypsT p c) hp hh 3 hs (fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; trivial)
    refine ⟨rulesFrom_fine hf, fun t ht => ?_⟩
    simp only [List.mem_filterMap, id] at ht
    obtain ⟨f, hf1, rfl⟩ := ht
    exact hf _ hf1

/-! ### Laws as facts -/

/-- The law is true of these values. -/
def Holds (p : Prog) (l : Law) (args : List C) : Prop := Tru p.sem (upd (l.params.map (·.1)).reverse (nth args.reverse) C.fv) l.body

/-- **The law is true**: its statement evaluates to `true` for all values of its parameter types. -/
def LawTrue (p : Prog) (l : Law) : Prop := ∀ args, MemL p (l.params.map (·.2)) args → Holds p l args

/--
What may be assumed about the laws a proof uses. `V` is the value of parameter
`i`, on which the proof goes by induction: uses of the law itself are on
smaller values of that parameter.
-/
structure Uses (p : Prog) (laws : List Law) (me : String) (i : Nat) (V : C) (log : Log) : Prop where
  deps : ∀ n, .dep n ∈ log → ∀ l, laws.find? (·.name == n) = some l → LawTrue p l
  selfs : ∀ s, .self s ∈ log → i ∈ s
  ih : ∀ l, laws.find? (·.name == me) = some l → ∀ args, MemL p (l.params.map (·.2)) args → csize (nth args i) < csize V → i < args.length → Holds p l args
  val : ∀ l, laws.find? (·.name == me) = some l → ∀ q, l.params[i]? = some q → Mem p q.2 V

theorem Uses.left {laws self i V} {a b : Log} (h : Uses p laws self i V (a ++ b)) : Uses p laws self i V a :=
  ⟨fun n hn => h.deps n (List.mem_append_left _ hn), fun s hs => h.selfs s (List.mem_append_left _ hs), h.ih, h.val⟩
theorem Uses.right {laws self i V} {a b : Log} (h : Uses p laws self i V (a ++ b)) : Uses p laws self i V b :=
  ⟨fun n hn => h.deps n (List.mem_append_right _ hn), fun s hs => h.selfs s (List.mem_append_right _ hs), h.ih, h.val⟩

def lst (s : List (List String)) (i : Nat) : List String := (s[i]?).getD []

/-- The variables have values of their types that make the hypotheses true. -/
structure Sat (p : Prog) (c : Ctx) (i : Nat) (V : C) (ρ : String → C) : Prop where
  typed : Typed p c.vars ρ
  hyps : HypsT p c ρ
  same : ∀ x ∈ lst c.same i, ρ x = V
  small : ∀ x ∈ lst c.small i, csize (ρ x) < csize V

theorem mem_names {vs : TVars} {x : String} (h : x ∈ vs.map (·.1)) : ∃ T, tyOf vs x = some T := by
  induction vs with
  | nil => cases h
  | cons q vs ih =>
    unfold tyOf at ih ⊢
    simp only [List.find?_cons]
    by_cases e : q.1 = x
    · exact ⟨q.2, by simp [e]⟩
    · have : (q.1 == x) = false := by simpa using e
      rw [this]
      exact ih (by simpa [Ne.symm e] using h)

theorem Typed.val {vs : TVars} {ρ} (h : Typed p vs ρ) {x : String} (hx : x ∈ vs.map (·.1)) : Ev p.sem (ρ x) (ρ x) 0 := by
  obtain ⟨T, hT⟩ := mem_names hx
  exact (h.2 x T hT).val.1

theorem checkArgs_ok {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {vs : TVars} {ρ} (hρ : Typed p vs ρ) : {ts : List Ty} → {as : List Term} → checkArgs ⟨p, vs, [], false⟩ ts as = true →
    FreeInL (· ∈ vs.map (·.1)) as ∧ ∃ us, EvalsL p.sem (trL [] ρ as) us ∧ MemL p ts us
  | [], [], _ => ⟨trivial, [], evalsL_nil.2 rfl, trivial⟩
  | [], _ :: _, h => by simp [checkArgs] at h
  | _ :: _, [], h => by simp [checkArgs] at h
  | t :: ts, a :: as, h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    obtain ⟨v, h1, h2⟩ := check_ok hp h.1 hρ
    obtain ⟨h3, us, h4, h5⟩ := checkArgs_ok hp hρ h.2
    have hs := h.1
    simp only [check, Bool.and_eq_true] at hs
    exact ⟨⟨inScope_free hs.1, h3⟩, v :: us, evalsL_cons.2 ⟨_, _, rfl, h1, h4⟩, h2, h5⟩

theorem checkArgs_free {vs : TVars} : {ts : List Ty} → {as : List Term} → checkArgs ⟨p, vs, [], false⟩ ts as = true → FreeInL (· ∈ vs.map (·.1)) as ∧ ts.length = as.length
  | [], [], _ => ⟨trivial, rfl⟩
  | [], _ :: _, h => by simp [checkArgs] at h
  | _ :: _, [], h => by simp [checkArgs] at h
  | t :: ts, a :: as, h => by
    simp only [checkArgs, Bool.and_eq_true] at h
    have hs := h.1
    simp only [check, Bool.and_eq_true] at hs
    have := checkArgs_free h.2
    exact ⟨⟨inScope_free hs.1, this.1⟩, by simp [this.2]⟩

theorem nfArgs_ok (hp : p.Tidy) {scope : List String} {rs : Rules} (hr : RulesFree (· ∈ scope) rs) : {as es : List Term} → {st st' : St} → nfArgs p scope rs as st = some (es, st') →
    FreeInL (· ∈ scope) as → FreeInL (· ∈ scope) es ∧ es.length = as.length ∧ ∀ ρ, ClE ρ → RulesOK p.sem ρ rs → All2 (Le p.sem) (trL [] ρ as) (trL [] ρ es)
  | [], es, st, st', h, _ => by simp only [nfArgs] at h; cases h; exact ⟨trivial, rfl, fun _ _ _ => trivial⟩
  | a :: as, es, st, st', h, hf => by
    simp only [nfArgs] at h
    split at h
    · cases h
    · next a1 st1 h1 =>
      split at h
      · cases h
      · next es1 st2 h2 =>
        cases h
        obtain ⟨n1, n2⟩ := nfS_nil hp h1 hr hf.1
        obtain ⟨m1, m2, m3⟩ := nfArgs_ok hp hr h2 hf.2
        exact ⟨⟨n1, m1⟩, by simp [m2], fun ρ hρ hr => ⟨n2 ρ hρ hr, m3 ρ hρ hr⟩⟩

/-- Argument `j` of an inductive use is smaller than parameter `j`, and why. `i` is the position where `ps` and `as` start. -/
def Shrunk (E : PEnv) (c : Ctx) (r : RuleSet) (i : Nat) (ps : List (String × Ty)) (as : List Term) (j : Nat) : Prop :=
  ∃ k q a, j = i + k ∧ ps[k]? = some q ∧ as[k]? = some a ∧
    ((∃ x, a = .var x ∧ x ∈ lst c.small j) ∨ (q.2 = .int ∧ ∃ y ∈ lst c.same j, y ∈ c.names ∧ ∃ st1 g st2, nfS E.prog c.names r.rules (belowGoal a y) [] st1 = some (g, st2) ∧
      decideArith E.ord r.facts g = true))

theorem selfArgs_ok {E : PEnv} {c : Ctx} {r : RuleSet} : {ps : List (String × Ty)} → {as : List Term} → {i : Nat} → {st st' : St} → {is : List Nat} →
    selfArgs E c r i ps as st = some (is, st') → ∀ j ∈ is, Shrunk E c r i ps as j
  | [], _, _, _, _, _, h => by simp only [selfArgs] at h; cases h; simp
  | _ :: _, [], _, _, _, _, h => by simp only [selfArgs] at h; cases h; simp
  | q :: ps, a :: as, i, st, st', is, h => by
    simp only [selfArgs] at h
    split at h
    · cases h
    · next below st1 hb =>
      split at h
      · cases h
      · next is' st2 hs =>
        cases h
        have tail : ∀ j ∈ is', Shrunk E c r i (q :: ps) (a :: as) j := fun j hj => by
          obtain ⟨k, q', a', e, h1, h2, h3⟩ := selfArgs_ok hs j hj
          exact ⟨k + 1, q', a', by omega, by simpa using h1, by simpa using h2, h3⟩
        intro j hj
        split at hj
        · next hor =>
          cases hj with
          | tail _ hj => exact tail j hj
          | head =>
            refine ⟨0, q, a, rfl, rfl, rfl, ?_⟩
            rw [Bool.or_eq_true] at hor
            rcases hor with hp | hl
            · left
              cases a <;> simp only [aliasOf, Bool.false_eq_true] at hp
              next x => exact ⟨x, rfl, by simpa [lst] using hp⟩
            · right
              subst hl
              split at hb
              · cases hb
              · next y hy =>
                split at hy
                · next hq =>
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hb
                  obtain ⟨⟨g, st3⟩, h1, h2, _⟩ := hb
                  exact ⟨hq, y, by simpa [lst] using List.mem_of_find?_eq_some hy, by simpa using List.find?_some hy, _, g, st3, h1, h2⟩
                · cases hy
        · exact tail j hj

theorem resolve_ok {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {E : PEnv} (hE : E.prog = p) {c : Ctx} (hc : CtxOK c) {f : Fact} {fuel fuel' : Nat}
    {t : Term} {rs : Rules} {log : Log} (h : resolveFact E c f fuel = some (t, rs, fuel', log)) {i : Nat} {V : C} (hlb : ∀ l ∈ E.laws, FreeIn (fun x => x ∈ l.params.map (·.1)) l.body) :
    FreeIn (· ∈ c.names) t ∧ FineR p (· ∈ c.names) (HypsT p c) rs ∧ ∀ ρ, Sat p c i V ρ → Uses p E.laws E.self i V log → Tru p.sem ρ t := by
  have hp' := progOK_of hp
  cases f with
  | hyp n =>
    simp only [resolveFact] at h
    split at h
    · next j r hj hr =>
      split at h
      · next t1 ht =>
        split at h
        · cases h
          obtain ⟨h1, h2⟩ := rulesOf_fine hp'.tidy hE hc hr
          have := h2 _ (List.mem_of_getElem? ht)
          exact ⟨this.1, h1, fun ρ hs _ => this.2 ρ hs.typed.1 hs.hyps⟩
        · cases h
      · cases h
    · cases h
  | law n args =>
    simp only [resolveFact] at h
    split at h
    · cases h
    · next l hl =>
      split at h
      · next hca =>
        simp only [Ctx.env, hE] at hca
        split at h
        · cases h
        · next r hr =>
          split at h
          · cases h
          · next es st1 hn =>
            split at h
            · cases h
            next use st1' huse =>
            split at h
            · cases h
            · next t1 st2 ht =>
              cases h
              rw [hE] at hn ht
              obtain ⟨h1, hfacts⟩ := rulesOf_fine hp'.tidy hE hc hr
              obtain ⟨a1, a2⟩ := checkArgs_free hca
              obtain ⟨b1, b2, b3⟩ := nfArgs_ok hp'.tidy h1.1 hn a1
              have hlen : (l.params.map (·.1)).length = es.length := by rw [b2, ← a2]; simp
              have hbody := hlb l (List.mem_of_find?_eq_some hl)
              obtain ⟨c1, c2⟩ := nfS_ok hp'.tidy ht h1.1 (hbody.mono (fun x hx => envF_bind hlen b1 (.inl hx)) _)
              refine ⟨c1, h1, fun ρ hs hu => ?_⟩
              obtain ⟨_, us, e1, e2⟩ := checkArgs_ok hp hs.typed hca
              have hcl := hs.typed.1
              have hle : All2 (Le p.sem) us (trL [] ρ es) := All2.trans (R := Le p.sem) (S := Le p.sem) (fun _ _ _ => Le.trans) (e1.from (trL_cl hcl args [])) (b3 ρ hcl (h1.2 ρ hcl hs.hyps))
              have hcu : ClL 0 us := (MemL.val e2).2
              have hholds : Holds p l us := by
                by_cases hns : n = E.self
                · simp only [hns, beq_self_eq_true, ite_true, Option.map_eq_some_iff, Prod.mk.injEq] at huse
                  obtain ⟨⟨is, st3⟩, hsa, rfl, _⟩ := huse
                  obtain ⟨k, q, a, hk, hq, ha, hsmall⟩ := selfArgs_ok hsa i (hu.selfs is (by simp))
                  simp only [Nat.zero_add] at hk; subst hk
                  have hfind := hns ▸ hl
                  have haf := freeInL_iff.1 a1 _ (List.mem_of_getElem? ha)
                  obtain ⟨u, hu1, hu2⟩ := (evalsL_all2.1 e1).get? (i := i) (a := tr [] ρ a) (by rw [trL_eq_map, List.getElem?_map, ha]; rfl)
                  have hn' : nth us i = u := by simp [nth, List.getD_eq_getElem?_getD, hu1]
                  refine hu.ih l hfind us e2 ?_ (by rw [List.getElem?_eq_some_iff] at hu1; exact hu1.1)
                  rw [hn']
                  rcases hsmall with ⟨x, rfl, hxs⟩ | ⟨hq2, y, hys, hyn, st4, g, st5, hg, harith⟩
                  · have := evals_val (hs.typed.val haf) hu2
                    subst this
                    exact hs.small x hxs
                  · obtain ⟨u', hu', hm⟩ := All2.get? e2 (i := i) (a := q.2) (by rw [List.getElem?_map, hq]; rfl)
                    rw [hu1] at hu'; cases hu'
                    rw [hq2] at hm
                    obtain ⟨m, rfl⟩ := mem_int.1 hm
                    have hV := hu.val l hfind q hq
                    rw [hq2] at hV
                    obtain ⟨n', hV⟩ := mem_int.1 hV
                    have hy := hs.same y hys
                    rw [hV] at hy ⊢
                    rw [hE] at hg
                    obtain ⟨_, hle⟩ := nfS_nil hp'.tidy hg h1.1 (show FreeIn (· ∈ c.names) (belowGoal a y) from ⟨⟨trivial, haf, trivial⟩, ⟨haf, hyn, trivial⟩, trivial⟩)
                    have hb := (hle ρ hcl (h1.2 ρ hcl hs.hyps)).bool (below_evals hu2 hy)
                    exact below_size (decideArith_ok (fun t ht => (hfacts t ht).2 ρ hcl hs.hyps) harith hb)
                · have : use = .dep n := by simp [hns] at huse; exact huse.1.symm
                  subst this
                  exact hu.deps n (by simp) l hl us e2
              refine (c2 ρ _ hcl ((show ClE C.fv from cl_fv).upd (revCl hcu)) (h1.2 ρ hcl hs.hyps) (hbody.mono (fun x hx => envS_bind hlen hle (.inl hx)) _)).bool hholds
      · cases h

/-! ### Using a fact in the goal -/

theorem useFact_ok {A : String → Prop} {back : Bool} {g g' c : Term} {n : Nat} (h : useFact back g c = some (g', n)) (hg : FreeIn A g) (hc : FreeIn A c) :
    FreeIn A g' ∧ ∀ {P : Sem} {ρ}, ClE ρ → Tru P ρ c → Le P (tr [] ρ g) (tr [] ρ g') := by
  unfold useFact at h
  split at h
  · simp only [Option.some.injEq] at h
    cases back with
    | true =>
      obtain rfl := congrArg Prod.fst h
      exact ⟨replaceAll_free hc.1 hg, fun hρ ht => replaceAll_le hρ (eq_tru hρ ht).2⟩
    | false =>
      obtain rfl := congrArg Prod.fst h
      exact ⟨replaceAll_free hc.2.1 hg, fun hρ ht => replaceAll_le hρ (eq_tru hρ ht).1⟩
  · simp only [Option.some.injEq] at h
    obtain rfl := congrArg Prod.fst h
    refine ⟨replaceAll_free trivial hg, fun hρ ht => replaceAll_le hρ ?_⟩
    exact fls_rule (evals_not_tr ht) (_, FALSE) (List.mem_singleton.2 rfl)
  · simp only at h
    split at h
    · simp only [Option.some.injEq] at h
      obtain rfl := congrArg Prod.fst h
      exact ⟨replaceAll_free trivial hg, fun hρ ht => replaceAll_le hρ (tru_rule ht (_, TRUE) (List.mem_singleton.2 rfl))⟩
    · cases h
  · simp only [Option.some.injEq] at h
    obtain rfl := congrArg Prod.fst h
    exact ⟨replaceAll_free trivial hg, fun hρ ht => replaceAll_le hρ (tru_rule ht (_, TRUE) (List.mem_singleton.2 rfl))⟩

theorem useFacts_ok {A : String → Prop} {back : Bool} : {cs : List Term} → {g g' : Term} → {n : Nat} → useFacts back g cs = some (g', n) → FreeIn A g → (∀ c ∈ cs, FreeIn A c) →
    FreeIn A g' ∧ ∀ {P : Sem} {ρ}, ClE ρ → (∀ c ∈ cs, Tru P ρ c) → Le P (tr [] ρ g) (tr [] ρ g')
  | [], g, g', n, h, hg, _ => by simp only [useFacts] at h; cases h; exact ⟨hg, fun hρ _ => Le.refl (hρ.tr _)⟩
  | c :: cs, g, g', n, h, hg, hc => by
    simp only [useFacts] at h
    split at h
    · cases h
    · next g1 n1 h1 =>
      split at h
      · cases h
      · next g2 n2 h2 =>
        cases h
        obtain ⟨a1, a2⟩ := useFact_ok h1 hg (hc c (by simp))
        obtain ⟨b1, b2⟩ := useFacts_ok h2 a1 fun d hd => hc d (List.mem_cons_of_mem _ hd)
        exact ⟨b1, fun hρ ht => (a2 hρ (ht c (by simp))).trans (b2 hρ fun d hd => ht d (List.mem_cons_of_mem _ hd))⟩

/-! ### Cases -/

theorem freshField_ok {taken : List String} {b x : String} (h : freshField taken b = some x) : x ∉ taken := by
  unfold freshField at h
  split at h
  · next hb => cases h; simpa using hb
  · have : ∀ g n, freshField.go taken b g n = some x → x ∉ taken := by
      intro g
      induction g with
      | zero => intro n h; simp [freshField.go] at h
      | succ g ih =>
        intro n h
        simp only [freshField.go] at h
        split at h
        · exact ih _ h
        · next hb => cases h; simpa using hb
    exact this _ _ h

theorem fieldNames_ok {used vars : List String} {binders : List (String × String)} : {fs : List String} → {taken xs : List String} → fieldNames used vars binders taken fs = some xs →
    xs.length = fs.length ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ vars ∧ x ∉ taken
  | [], taken, xs, h => by simp only [fieldNames] at h; cases h; exact ⟨rfl, .nil, by simp⟩
  | f :: fs, taken, xs, h => by
    simp only [fieldNames] at h
    cases hg : fieldName used vars binders taken f with
    | none => simp [hg] at h
    | some x =>
      have hx : x ∉ vars ∧ x ∉ taken := by
        unfold fieldName at hg
        split at hg
        · split at hg
          · cases hg
          · next hn => cases hg; simp only [List.contains_iff_mem, List.mem_append, not_or] at hn; exact ⟨hn.1.2, hn.2⟩
        · have := freshField_ok hg; simpa using this
      simp only [hg] at h
      split at h
      · cases h
      · next ys hy =>
        cases h
        obtain ⟨h1, h2, h3⟩ := fieldNames_ok hy
        refine ⟨by simp [h1], List.nodup_cons.2 ⟨fun hm => (h3 x hm).2 (by simp), h2⟩, ?_⟩
        intro y hy
        cases hy with
        | head => exact hx
        | tail _ hy => exact ⟨(h3 y hy).1, fun hm => (h3 y hy).2 (List.mem_cons_of_mem _ hm)⟩

theorem substHyps_ok {m : Env} : {hs rs : List (String × Term)} → substHyps m hs = some rs → ∀ r ∈ rs, ∃ h ∈ hs, subst h.2 m = some r.2
  | [], rs, h => by simp only [substHyps] at h; cases h; simp
  | q :: hs, rs, h => by
    simp only [substHyps] at h
    split at h
    · next t r h1 h2 =>
      cases h
      intro x hx
      cases hx with
      | head => exact ⟨q, by simp, h1⟩
      | tail _ hx => obtain ⟨q', hq, e⟩ := substHyps_ok h2 x hx; exact ⟨q', List.mem_cons_of_mem _ hq, e⟩
    · cases h

theorem tyOf_filter {vs : TVars} {x y : String} : tyOf (vs.filter (·.1 != x)) y = if y = x then none else tyOf vs y := by
  induction vs with
  | nil => simp [tyOf]
  | cons q vs ih =>
    unfold tyOf at ih ⊢
    simp only [List.filter_cons]
    by_cases hq : q.1 = x
    · have : (q.1 != x) = false := by simpa using hq
      simp only [this, Bool.false_eq_true, ite_false, ih, List.find?_cons]
      by_cases hy : y = x
      · simp [hy]
      · have : (q.1 == y) = false := by simpa [hq] using Ne.symm hy
        simp [hy, this]
    · have : (q.1 != x) = true := by simpa using hq
      simp only [this, ite_true, List.find?_cons, ih]
      by_cases hy : q.1 = y
      · have : y ≠ x := fun e => hq (hy.trans e)
        simp [hy, this]
      · have : (q.1 == y) = false := by simpa using hy
        rw [this]; exact ih

theorem names_bind {ps vs : TVars} {x : String} : x ∈ (ps.reverse ++ vs).map (·.1) ↔ x ∈ ps.map (·.1) ∨ x ∈ vs.map (·.1) := by simp

theorem lst_map {f : List String → List String} {s : List (List String)} {i : Nat} (hf : f [] = []) : lst (s.map f) i = f (lst s i) := by
  unfold lst
  rw [List.getElem?_map]
  cases s[i]? <;> simp [hf]

theorem mem_upd {ns : List String} {us : List C} (hl : ns.length = us.length) {x : String} (h : x ∈ ns) {δ : String → C} : upd ns.reverse (nth us.reverse) δ x ∈ us := by
  obtain ⟨j, hj⟩ := idx_some_mem (show x ∈ ns.reverse by simpa using h)
  have hlt := idx_lt hj
  have h2 : j < us.reverse.length := by simpa [hl] using hlt
  simp only [upd, hj, nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  simp

/-- The value of a case, read off a member of the type: values for the fields that make the case's term mean it. -/
theorem case_value (hp : p.Datas) {ty : Ty} {w : C} (hm : Mem p ty w) {splits : List Split} (hs : splitsOf p ty = some splits) :
    ∃ s ∈ splits, (∀ s' ∈ splits, s'.label = s.label → s' = s) ∧ ∀ names : List String, names.length = s.fields.length → names.Nodup → ∀ ρ, ClE ρ →
      ∃ us, MemL p (s.fields.map (·.2)) us ∧ (∀ u ∈ us, csize u < csize w) ∧ tr [] (upd names.reverse (nth us.reverse) ρ) (caseValue ty s names) = w ∧
        (ty = .bool → w = .bool (s.tag == "true")) := by
  cases ty with
  | bool =>
    simp only [splitsOf, Option.some.injEq] at hs; subst hs
    obtain ⟨b, rfl⟩ := mem_bool.1 hm
    cases b with
    | true =>
      refine ⟨⟨"true", "true", []⟩, by simp, by simp, fun names hl _ ρ _ => ⟨[], trivial, by simp, rfl, fun _ => rfl⟩⟩
    | false =>
      refine ⟨⟨"false", "false", []⟩, by simp, by simp, fun names hl _ ρ _ => ⟨[], trivial, by simp, rfl, fun _ => rfl⟩⟩
  | data n args =>
    obtain ⟨d, k, vs, hd, hk, rfl, hv⟩ := (mem_data hp).1 hm
    simp only [splitsOf, hd, Option.some.injEq] at hs; subst hs
    have hdm := dataOf_mem hd
    refine ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, ?_, ?_⟩
    · intro s' hs' hl
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hs'
      simp only at hl
      have : k' = k := by
        by_cases hn : n = LIST
        · subst hn
          have : d = listDecl := by simpa [Prog.dataOf, Prog.allDatas, listDecl] using hd.symm
          subst this
          simp only [listDecl, List.mem_cons, List.not_mem_nil, or_false] at hk hk'
          rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp at hl ⊢
        · have hnb : (n == LIST) = false := by simpa using hn
          simp only [hnb, Bool.false_eq_true, ite_false] at hl
          rcases hp.tagged d hdm with h1 | h1
          · match hc : d.ctors, h1 with
            | [c], _ => rw [hc] at hk hk'; simp only [List.mem_singleton] at hk hk'; rw [hk, hk']
          · have e1 : (k.tag == "") = false := by simpa using h1 k hk
            have e2 : (k'.tag == "") = false := by simpa using h1 k' hk'
            simp only [e1, e2, Bool.false_eq_true, ite_false] at hl
            exact tag_unique hp hdm hk' hk hl
      rw [this]
    · intro names hl hnd ρ hρ
      simp only [ctorFields, List.length_map] at hl
      have hfn : ((ctorFields d k args).map (·.1)).Nodup := by
        have := hp.fields d hdm k hk
        simpa [ctorFields, List.map_map, Function.comp_def] using this
      have hsn : ((sortF (ctorFields d k args)).map (·.1)).Nodup := by rw [← sortNames_eq]; exact nodup_sortNames hfn
      have hlen : ((sortF (ctorFields d k args)).map (·.1)).length = vs.length := by have := memL_len hv; simpa using this
      have pick : ∀ l : TVars, (∀ q ∈ l, q ∈ ctorFields d k args) → ∃ us, fieldsOf ((sortF (ctorFields d k args)).map (·.1)) vs (l.map (·.1)) = some us ∧ MemL p (l.map (·.2)) us := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], rfl, trivial⟩
        | cons q l ih =>
          intro h
          obtain ⟨us, g1, g2⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
          obtain ⟨u, g3, g4⟩ := field_pick hsn hv (f := q.1) (T := q.2) (mem_sortF.2 (h q (by simp)))
          exact ⟨u :: us, by simp [fieldsOf, g1, g3], g4, g2⟩
      obtain ⟨us, g1, g2⟩ := pick _ fun _ h => h
      have hul := (fieldsOf_mem g1).1
      have hul' : names.length = us.length := by rw [hul]; simp [ctorFields, hl]
      refine ⟨us, g2, fun u hu => ?_, ?_, fun h => by cases h⟩
      · have := csize_mem ((fieldsOf_mem g1).2 u hu); simp only [csize]; omega
      · have hround := fields_round hfn (sortNames_eq _).symm hlen g1
        have hb : (Ty.data n args = Ty.bool) = False := by simp
        simp only [caseValue, hb, ite_false, tr]
        rw [trL_vars hnd hul', hround, List.map_fst_zip (by omega), List.map_snd_zip (by omega)]
  | int | str | num | never | fn | tvar => simp [splitsOf] at hs

/-- The context of an arm is satisfied by extending the variables with the fields of the case. -/
theorem arm_ok {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {c c' : Ctx} (hc : CtxOK c) {ty : Ty} {t : Term} {splits : List Split} {a : PArm}
    (h : armCtx c ty t splits a = some c') (ht : FreeIn (· ∈ c.names) t) (hfn : asVar c t = none → hasFn ty = false) :
    CtxOK c' ∧ ∀ {i V ρ w}, Sat p c i V ρ → Evals p.sem (tr [] ρ t) w → Mem p ty w →
      ∀ s ∈ splits, s.label = a.tag → (∀ s' ∈ splits, s'.label = s.label → s' = s) →
      (∀ names : List String, names.length = s.fields.length → names.Nodup → ∀ ρ, ClE ρ →
        ∃ us, MemL p (s.fields.map (·.2)) us ∧ (∀ u ∈ us, csize u < csize w) ∧ tr [] (upd names.reverse (nth us.reverse) ρ) (caseValue ty s names) = w ∧
          (ty = .bool → w = .bool (s.tag == "true"))) →
      ∃ ρ', Sat p c' i V ρ' ∧ tr [] ρ' c'.goal = tr [] ρ c.goal := by
  have hpo := progOK_of hp
  unfold armCtx at h
  split at h
  · cases h
  · next s0 hs0 =>
    have hs0m := List.mem_of_find?_eq_some hs0
    have hs0l : s0.label = a.tag := by simpa using List.find?_some hs0
    split at h
    · cases h
    · split at h
      · cases h
      · next names hnm =>
        obtain ⟨n1, n2, n3⟩ := fieldNames_ok hnm
        simp only [List.length_map] at n1
        have hzip1 : (names.zip (s0.fields.map (·.2))).map (·.1) = names := List.map_fst_zip (by simp [n1])
        have hzip2 : (names.zip (s0.fields.map (·.2))).map (·.2) = s0.fields.map (·.2) := List.map_snd_zip (by simp [n1])
        have hvalf : FreeIn (· ∈ names) (caseValue ty s0 names) := by
          unfold caseValue
          split
          · split <;> trivial
          · exact freeInL_iff.2 fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hy
        simp only at h
        split at h
        · next x hx =>
          -- the split term is the variable `x`
          have htx : t = .var x ∧ x ∈ c.names := by
            cases t <;> simp only [asVar] at hx <;> try (cases hx; done)
            split at hx
            · next hm => cases hx; exact ⟨rfl, by simpa using hm⟩
            · cases hx
          obtain ⟨rfl, hxn⟩ := htx
          split at h
          · cases h
          · unfold varCtx at h
            simp only at h
            split at h
            · next hyps goal hh hg =>
              cases h
              have hnames : ∀ z, z ∈ ((names.zip (s0.fields.map (·.2))).reverse ++ c.vars.filter (·.1 != x)).map (·.1) ↔ z ∈ names ∨ (z ∈ c.names ∧ z ≠ x) := by
                intro z
                rw [names_bind, hzip1]
                simp only [Ctx.names, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
                constructor
                · rintro (h | ⟨q, ⟨h1, h2⟩, rfl⟩)
                  · exact .inl h
                  · exact .inr ⟨⟨q, h1, rfl⟩, h2⟩
                · rintro (h | ⟨⟨q, h1, rfl⟩, h2⟩)
                  · exact .inl h
                  · exact .inr ⟨q, ⟨h1, h2⟩, rfl⟩
              have hfm : ∀ z, z ∈ c.names → Fn [(x, caseValue ty s0 names)] (fun z => z ∈ ((names.zip (s0.fields.map (·.2))).reverse ++ c.vars.filter (·.1 != x)).map (·.1)) z := by
                intro z hz
                unfold Fn
                rw [get_cons]
                by_cases hzx : z = x
                · simp only [hzx, ite_true]; exact hvalf.mono (fun y hy => (hnames y).2 (.inl hy)) _
                · simp only [hzx, ite_false, Env.get, List.find?_nil, Option.map_none]; exact (hnames z).2 (.inr ⟨hz, hzx⟩)
              refine ⟨⟨fun q hq => ?_, subst_free hg hc.goal hfm, by simp [hc.len]⟩, ?_⟩
              · obtain ⟨q', hq', e⟩ := substHyps_ok hh q hq
                exact subst_free e (hc.hyps q' hq') hfm
              · intro i V ρ w hs hw hmw s hsm hsl huq hval
                have : s0 = s := huq s0 hs0m (hs0l.trans hsl.symm)
                subst this
                obtain ⟨us, u1, u2, u3, _⟩ := hval names (by simp [n1]) n2 ρ hs.typed.1
                have hul := memL_len u1
                simp only [List.length_map] at hul
                have hnu : names.length = us.length := by omega
                have hxv := evals_val (hs.typed.val hxn) hw
                subst hxv
                have hcu : ClL 0 us := (MemL.val u1).2
                have hcl : ClE (upd names.reverse (nth us.reverse) ρ) := hs.typed.1.upd (revCl hcu)
                have out : ∀ z, z ∉ names → upd names.reverse (nth us.reverse) ρ z = ρ z := fun z hz => upd_out (by simpa using hz)
                have same : ∀ {e e' : Term}, subst e [(x, caseValue ty s0 names)] = some e' → FreeIn (· ∈ c.names) e →
                    tr [] (upd names.reverse (nth us.reverse) ρ) e' = tr [] ρ e := by
                  intro e e' he hf
                  rw [subst_tr he]
                  refine tr_congr e [] hf fun z hz _ => ?_
                  rw [get_cons]
                  by_cases hzx : z = x
                  · subst hzx; simp only [ite_true]; exact u3
                  · simp only [hzx, ite_false, Env.get, List.find?_nil, Option.map_none]
                    exact out z fun hm => (n3 z hm).1 hz
                refine ⟨upd names.reverse (nth us.reverse) ρ, ⟨⟨hcl, ?_⟩, ?_, ?_, ?_⟩, same hg hc.goal⟩
                · -- types
                  have hb : TyE p (c.vars.filter (·.1 != x)) (fun _ => none) ρ := by
                    intro y U hy
                    rw [tyOf_filter] at hy
                    split at hy
                    · cases hy
                    · rw [substTy_none]; exact hs.typed.2 y U hy
                  have := hb.bind (ps := names.zip (s0.fields.map (·.2))) (us := us) (by
                    have : (names.zip (s0.fields.map (·.2))).map (fun q => substTy (fun _ => none) q.2) = s0.fields.map (·.2) := by
                      simp only [substTy_none]; exact hzip2
                    rw [this]; exact u1)
                  rw [hzip1] at this
                  intro y U hy
                  have := this y U hy
                  rwa [substTy_none] at this
                · intro q hq
                  obtain ⟨q', hq', e⟩ := substHyps_ok hh q hq
                  unfold Tru
                  rw [same e (hc.hyps q' hq')]
                  exact hs.hyps q' hq'
                · intro y hy
                  rw [lst_map (by simp [forget, without])] at hy
                  obtain ⟨h1, h2⟩ := mem_without.1 hy
                  rw [out y fun hm => h2 (List.mem_cons_of_mem _ hm)]
                  exact hs.same y h1
                · intro y hy
                  have hzl : ((c.same.zip c.small)[i]?) = some (lst c.same i, lst c.small i) ∨ ((c.same.zip c.small)[i]?) = none := by
                    cases h1 : c.same[i]? with
                    | none => right; rw [List.getElem?_eq_none]; rw [List.getElem?_eq_none_iff] at h1; simp; omega
                    | some l1 =>
                      cases h2 : c.small[i]? with
                      | none =>
                        rw [List.getElem?_eq_none_iff] at h2
                        rw [List.getElem?_eq_some_iff] at h1
                        have := h1.1; have := hc.len; omega
                      | some l2 => left; simp [lst, List.getElem?_zip_eq_some, h1, h2]
                  unfold lst at hy
                  rw [List.getElem?_map] at hy
                  rcases hzl with hz | hz
                  · rw [hz] at hy
                    simp only [Option.map_some, Option.getD_some] at hy
                    split at hy
                    · next hgrow =>
                      have hxN : csize (ρ x) ≤ csize V := by
                        simp only [Bool.or_eq_true, List.contains_iff_mem] at hgrow
                        rcases hgrow with h | h
                        · rw [hs.same x h]; exact Nat.le_refl _
                        · exact Nat.le_of_lt (hs.small x h)
                      rcases List.mem_append.1 hy with hy | hy
                      · by_cases hyn : y ∈ names
                        · have := u2 _ (mem_upd (δ := ρ) hnu hyn); omega
                        · rw [out y hyn]; exact hs.small y (mem_without.1 hy).1
                      · have := u2 _ (mem_upd (δ := ρ) hnu hy); omega
                    · obtain ⟨h1, h2⟩ := mem_without.1 hy
                      rw [out y fun hm => h2 (List.mem_cons_of_mem _ hm)]
                      exact hs.small y h1
                  · rw [hz] at hy; simp at hy
            · cases h
        · next hx =>
          split at h
          · cases h
          · next hyp _ =>
            cases h
            have hty := hfn hx
            have hsub : ∀ z, z ∈ c.names → z ∈ ((names.zip (s0.fields.map (·.2))).reverse ++ c.vars).map (·.1) := by
              intro z hz; rw [names_bind]; exact .inr hz
            have hnew : ∀ z, z ∈ names → z ∈ ((names.zip (s0.fields.map (·.2))).reverse ++ c.vars).map (·.1) := by
              intro z hz; rw [names_bind, hzip1]; exact .inl hz
            refine ⟨⟨fun q hq => ?_, hc.goal.mono hsub _, by simp [termCtx, hc.len]⟩, ?_⟩
            · simp only [termCtx, List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact (hc.hyps q hq).mono hsub _
              · simp only
                split
                · split
                  · exact ht.mono hsub _
                  · exact ⟨ht.mono hsub _, trivial⟩
                · exact ⟨ht.mono hsub _, hvalf.mono hnew _, trivial⟩
            · intro i V ρ w hs hw hmw s hsm hsl huq hval
              have : s0 = s := huq s0 hs0m (hs0l.trans hsl.symm)
              subst this
              obtain ⟨us, u1, u2, u3, u4⟩ := hval names (by simp [n1]) n2 ρ hs.typed.1
              have hcu : ClL 0 us := (MemL.val u1).2
              have hcl : ClE (upd names.reverse (nth us.reverse) ρ) := hs.typed.1.upd (revCl hcu)
              have out : ∀ z, z ∉ names → upd names.reverse (nth us.reverse) ρ z = ρ z := fun z hz => upd_out (by simpa using hz)
              have same : ∀ {e : Term}, FreeIn (· ∈ c.names) e → tr [] (upd names.reverse (nth us.reverse) ρ) e = tr [] ρ e :=
                fun hf => tr_upd hf fun y hy hm => (n3 y (by simpa using hy)).1 hm
              refine ⟨upd names.reverse (nth us.reverse) ρ, ⟨⟨hcl, ?_⟩, ?_, ?_, ?_⟩, same hc.goal⟩
              · have hb : TyE p c.vars (fun _ => none) ρ := fun y U hy => by rw [substTy_none]; exact hs.typed.2 y U hy
                have := hb.bind (ps := names.zip (s0.fields.map (·.2))) (us := us) (by
                  have : (names.zip (s0.fields.map (·.2))).map (fun q => substTy (fun _ => none) q.2) = s0.fields.map (·.2) := by
                    simp only [substTy_none]; exact hzip2
                  rw [this]; exact u1)
                rw [hzip1] at this
                intro y U hy
                have := this y U hy
                rwa [substTy_none] at this
              · intro q hq
                simp only [termCtx, List.mem_append, List.mem_singleton] at hq
                rcases hq with hq | rfl
                · unfold Tru; rw [same (hc.hyps q hq)]; exact hs.hyps q hq
                · simp only
                  split
                  · next hb =>
                    have := u4 hb
                    split
                    · next htg => unfold Tru; rw [same ht, ← htg, ← this]; exact hw
                    · next htg =>
                      have htg : (s0.tag == "true") = false := by simpa using htg
                      unfold Tru
                      simp only [tr, trL, Op.canon, evals_not]
                      refine ⟨false, ?_, rfl⟩
                      rw [same ht, ← htg, ← this]; exact hw
                  · unfold Tru
                    simp only [tr, trL, Op.canon, evals_eq]
                    obtain ⟨r, hr⟩ := veq_total hpo.datas hmw w hmw hty
                    cases veq_self _ _ hr
                    refine ⟨w, w, true, by rw [same ht]; exact hw, ?_, hr, rfl⟩
                    rw [u3]; exact ⟨0, hmw.val.1⟩
              · intro y hy
                simp only [termCtx] at hy
                rw [lst_map (by simp [forget, without])] at hy
                obtain ⟨h1, h2⟩ := mem_without.1 hy
                rw [out y h2]; exact hs.same y h1
              · intro y hy
                simp only [termCtx] at hy
                rw [lst_map (by simp [forget, without])] at hy
                obtain ⟨h1, h2⟩ := mem_without.1 hy
                rw [out y h2]; exact hs.small y h1

/-! ### The rules -/

/-- What an accepted proof shows. -/
def Shows (p : Prog) (E : PEnv) (pf : Proof) : Prop := ∀ {c : Ctx} {fuel fuel' : Nat} {log : Log}, checkProof E pf c fuel = some (fuel', log) → CtxOK c →
  ∀ {i V ρ}, Uses p E.laws E.self i V log → Sat p c i V ρ → ∀ b, Evals p.sem (tr [] ρ c.goal) (.bool b) → b = true

theorem isB_tru {P : Sem} {ρ} {g : Term} (h : isB true g = true) : tr [] ρ g = .bool true := by rw [isB_eq h]; rfl

theorem arms_pick {E : PEnv} {c : Ctx} {ty : Ty} {t : Term} {splits : List Split} : {as : List PArm} → {bs : List Proof} → {fuel fuel' : Nat} → {log : Log} →
    checkArmsP E c ty t splits as bs fuel = some (fuel', log) → ∀ q ∈ as.zip bs, ∃ c' f1 f2 l1, armCtx c ty t splits q.1 = some c' ∧ checkProof E q.2 c' f1 = some (f2, l1) ∧ ∀ u ∈ l1, u ∈ log
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], _, _, _, _ => by simp
  | a :: as, b :: bs, fuel, fuel', log, h => by
    simp only [checkArmsP] at h
    split at h
    · cases h
    · next c' hc' =>
      split at h
      · cases h
      · next f1 l1 h1 =>
        split at h
        · cases h
        · next f2 l2 h2 =>
          cases h
          intro q hq
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨c', _, _, l1, hc', h1, fun u hu => List.mem_append_left _ hu⟩
          · obtain ⟨c2, g1, g2, l3, e1, e2, e3⟩ := arms_pick h2 q hq
            exact ⟨c2, g1, g2, l3, e1, e2, fun u hu => List.mem_append_right _ (e3 u hu)⟩

theorem Uses.sub {laws self i V} {a b : Log} (h : Uses p laws self i V b) (hs : ∀ u ∈ a, u ∈ b) : Uses p laws self i V a :=
  ⟨fun n hn => h.deps n (hs _ hn), fun s hn => h.selfs s (hs _ hn), h.ih, h.val⟩

section
variable {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {E : PEnv} (hE : E.prog = p) (hlb : ∀ l ∈ E.laws, FreeIn (fun x => x ∈ l.params.map (·.1)) l.body)
include hp hE hlb

mutual
theorem checkProof_ok : (pf : Proof) → Shows p E pf := by
  intro pf c fuel fuel' log h hc i V ρ hu hs b hb
  have hpo := progOK_of hp
  have hcl := hs.typed.1
  cases pf with
  | hole => simp [checkProof] at h
  | refl =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next r hr =>
      obtain ⟨h1, h2⟩ := rulesOf_fine hpo.tidy hE hc hr
      rw [hE] at h
      split at h
      · next g f1 hg =>
        split at h
        · next ht =>
          have := (nf_ok hpo.tidy hg h1.1 hc.goal).2 ρ hcl (h1.2 ρ hcl hs.hyps)
          have := this.bool hb
          rw [isB_tru (P := p.sem) ht, evals_bool] at this
          cases this; rfl
        · cases h
      · cases h
  | absurd =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next r hr =>
      obtain ⟨_, h2⟩ := rulesOf_fine hpo.tidy hE hc hr
      split at h
      · next ha =>
        simp only [RuleSet.absurd, List.any_eq_true] at ha
        obtain ⟨t, ht, hf⟩ := ha
        have := (h2 t ht).2 ρ hcl hs.hyps
        rw [isB_eq hf] at this
        have := evals_bool.1 this
        cases this
      · cases h
  | arith =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next r hr =>
      obtain ⟨h1, h2⟩ := rulesOf_fine hpo.tidy hE hc hr
      rw [hE] at h
      split at h
      · next g f1 hg =>
        split at h
        · next ht =>
          have hle := (nf_ok hpo.tidy hg h1.1 hc.goal).2 ρ hcl (h1.2 ρ hcl hs.hyps)
          have hb' := hle.bool hb
          simp only [Bool.or_eq_true] at ht
          rcases ht with ht | ht
          · rw [isB_tru (P := p.sem) ht, evals_bool] at hb'; cases hb'; rfl
          · exact decideArith_ok (fun t ht => (h2 t ht).2 ρ hcl hs.hyps) ht hb'
        · cases h
      · cases h
  | rewrite f back next =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next fact rules f1 l1 hf =>
      split at h
      · cases h
      · rw [hE] at h
        split at h
        · cases h
        · next g f2 hg =>
          split at h
          · cases h
          · split at h
            · cases h
            · next g' n hg' =>
              split at h
              · cases h
              · split at h
                · cases h
                · next f3 l2 hn =>
                  cases h
                  obtain ⟨a1, a2, a3⟩ := resolve_ok (i := i) (V := V) hp hE hc hf hlb
                  obtain ⟨b1, b2⟩ := nf_ok hpo.tidy hg a2.1 hc.goal
                  obtain ⟨c1, c2⟩ := useFacts_ok hg' b1 (conjs_free fact a1)
                  have hle := (b2 ρ hcl (a2.2 ρ hcl hs.hyps)).trans (c2 hcl (conjs_tru fact (a3 ρ hs hu.left)))
                  exact checkProof_ok next hn ⟨hc.hyps, c1, hc.len⟩ hu.right ⟨hs.typed, hs.hyps, hs.same, hs.small⟩ b (hle.bool hb)
  | have_ claim by_ hyp next =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next hck =>
      have hck : check (c.env E) claim .bool = true := by simpa using hck
      simp only [Ctx.env, hE] at hck
      split at h
      · cases h
      · split at h
        · cases h
        · next f1 l1 h1 =>
          split at h
          · cases h
          · next f2 l2 h2 =>
            cases h
            have hfree : FreeIn (· ∈ c.names) claim := by
              have := hck; simp only [check, Bool.and_eq_true] at this; exact inScope_free this.1
            obtain ⟨v, e1, e2⟩ := check_ok hp hck hs.typed
            obtain ⟨b', rfl⟩ := mem_bool.1 e2
            have := checkProof_ok by_ h1 ⟨hc.hyps, hfree, hc.len⟩ hu.left ⟨hs.typed, hs.hyps, hs.same, hs.small⟩ b' e1
            subst this
            refine checkProof_ok next h2 ⟨fun q hq => ?_, hc.goal, hc.len⟩ hu.right ⟨hs.typed, fun q hq => ?_, hs.same, hs.small⟩ b hb
            · rcases List.mem_append.1 hq with hq | hq
              · exact hc.hyps q hq
              · simp only [List.mem_singleton] at hq; subst hq; exact hfree
            · rcases List.mem_append.1 hq with hq | hq
              · exact hs.hyps q hq
              · simp only [List.mem_singleton] at hq; subst hq; exact e1
  | cases scrut arms bodies =>
    simp only [checkProof] at h
    split at h
    · cases h
    · next ty hty =>
      split at h
      · next splits r hsp hr =>
        rw [hE] at h hsp
        split at h
        · cases h
        · next t f1 ht =>
          split at h
          · cases h
          · next hcond =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, not_or, not_and, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq, bne_eq_false_iff_eq, Option.isNone_iff_eq_none] at hcond
            obtain ⟨⟨⟨_, hfn⟩, hlen⟩, hall⟩ := hcond
            obtain ⟨h1, _⟩ := rulesOf_fine hpo.tidy hE hc hr
            simp only [Ctx.env, hE] at hty
            have hfree : FreeIn (· ∈ c.names) scrut := by
              unfold synth at hty
              split at hty
              · next hsc => exact inScope_free hsc
              · cases hty
            obtain ⟨n1, n2⟩ := nf_ok hpo.tidy ht h1.1 hfree
            obtain ⟨v, ⟨k, e1⟩, e2⟩ := synth_ok hp hty hs.typed
            obtain ⟨w, j, e3, hvw⟩ := (n2 ρ hcl (h1.2 ρ hcl hs.hyps)).ev e1
            have hmw := e2.up hvw
            obtain ⟨s, hsm, huq, hval⟩ := case_value hpo.datas hmw hsp
            -- the arm for this case
            have hone := hall s hsm
            obtain ⟨a, ha⟩ : ∃ a, a ∈ arms.filter (·.tag == s.label) := by
              cases hf : arms.filter (·.tag == s.label) with
              | nil => rw [hf] at hone; simp at hone
              | cons a _ => exact ⟨a, by simp⟩
            obtain ⟨ham, hat⟩ := List.mem_filter.1 ha
            have hat : a.tag = s.label := by simpa using hat
            obtain ⟨j', hj', hja⟩ := List.getElem_of_mem ham
            have hjb : j' < bodies.length := by omega
            have hz : (a, bodies[j']) ∈ arms.zip bodies := by
              have : (arms.zip bodies)[j']? = some (a, bodies[j']) := by
                rw [List.getElem?_zip_eq_some]
                exact ⟨by rw [List.getElem?_eq_getElem hj', hja], List.getElem?_eq_getElem hjb⟩
              exact List.mem_of_getElem? this
            obtain ⟨c', g1, g2, l1, e4, e5, e6⟩ := arms_pick h _ hz
            obtain ⟨hc', harm⟩ := arm_ok hp hc e4 n1 hfn
            obtain ⟨ρ', hs', hgoal⟩ := harm hs ⟨j, e3⟩ hmw s hsm hat.symm huq hval
            refine bodies_ok bodies _ (List.getElem_mem hjb) e5 hc' (hu.sub e6) hs' b ?_
            rw [hgoal]; exact hb
      · cases h
theorem bodies_ok : (bs : List Proof) → ∀ b ∈ bs, Shows p E b := by
  intro bs
  cases bs with
  | nil => intro b hb; cases hb
  | cons a as =>
    intro b hb
    by_cases h : b = a
    · rw [h]; exact checkProof_ok a
    · exact bodies_ok as b (by cases hb with
        | head => exact absurd rfl h
        | tail _ h => exact h)
end
end

/-! ### Laws -/

theorem law_free {l : Law} (h : checkLaw p l = true) : FreeIn (fun x => x ∈ l.params.map (·.1)) l.body := by
  simp only [checkLaw, Bool.and_eq_true] at h
  have := h.2
  simp only [check, Bool.and_eq_true] at this
  exact (inScope_free this.1).mono (fun x hx => by simpa using hx) _

/-- A well-typed statement is `true` or `false` for members of its parameter types. -/
theorem law_bool {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {l : Law} (h : checkLaw p l = true) {args : List C} (ha : MemL p (l.params.map (·.2)) args) :
    ∃ b, Evals p.sem (tr [] (upd (l.params.map (·.1)).reverse (nth args.reverse) C.fv) l.body) (.bool b) := by
  simp only [checkLaw, Bool.and_eq_true] at h
  have ht : Typed p l.params.reverse (upd (l.params.map (·.1)).reverse (nth args.reverse) C.fv) := by
    refine ⟨(show ClE C.fv from cl_fv).upd (revCl (MemL.val ha).2), ?_⟩
    have := (tyE_nil (p := p) (θ := fun _ => none) (δ := C.fv)).bind (ps := l.params) (us := args) (by simp only [substTy_none]; exact ha)
    intro x T hx
    have := this x T (by simpa using hx)
    rwa [substTy_none] at this
  obtain ⟨v, h1, h2⟩ := check_ok hp h.2 ht
  obtain ⟨b, rfl⟩ := mem_bool.1 h2
  exact ⟨b, h1⟩

/-- **A law with an accepted proof is true**, if the laws it relies on are. -/
theorem checkNamed_ok {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {laws : List Law} {ord : List Lin → List C} (hls : ∀ l ∈ laws, FreeIn (fun x => x ∈ l.params.map (·.1)) l.body) {l : Law}
    (hl : checkLaw p l = true) (hfind : laws.find? (·.name == l.name) = some l) {names : List String} {pf : Proof} {deps : List String}
    (h : checkNamed p laws ord l names pf = some deps) (hd : ∀ n ∈ deps, ∀ l', laws.find? (·.name == n) = some l' → LawTrue p l') : LawTrue p l := by
  unfold checkNamed at h
  split at h
  · cases h
  · next hn =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true', Bool.not_eq_false] at hn
    obtain ⟨hnl, hnd⟩ := hn
    have hnd := nodupB_iff hnd
    split at h
    · cases h
    · next c hc =>
      split at h
      · cases h
      · next f1 log hpf =>
        simp only at h
        split at h
        · next huse =>
          cases h
          unfold initialCtx at hc
          split at hc
          · cases hc
          · next goal hg =>
            cases hc
            have hlf := law_free hl
            have hpn : (l.params.map (·.1)).length = (names.map Term.var).length := by simp [hnl]
            have hz1 : (names.zip (l.params.map (·.2))).map (·.1) = names := List.map_fst_zip (by simp [hnl])
            have hz2 : (names.zip (l.params.map (·.2))).map (·.2) = l.params.map (·.2) := List.map_snd_zip (by simp [hnl])
            have hcn : ∀ x, x ∈ names → x ∈ ((names.zip (l.params.map (·.2))).reverse).map (·.1) := by intro x hx; rw [List.map_reverse, hz1]; simpa using hx
            have hcok : CtxOK { vars := (names.zip (l.params.map (·.2))).reverse, hyps := [], goal := goal, same := names.map fun n => [n], small := names.map fun _ => [] } := by
              refine ⟨by simp, subst_free hg hlf fun z hz => ?_, by simp⟩
              have := envF_bind (env := []) (A := (· ∈ ((names.zip (l.params.map (·.2))).reverse).map (·.1))) hpn (freeInL_iff.2 fun t ht => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht; exact hcn y hy) (x := z) (.inl hz)
              exact this
            -- the parameter that every inductive use shrinks
            obtain ⟨i, hi⟩ : ∃ i, ∀ s, Use.self s ∈ log → i ∈ s := by
              have mem : ∀ s, Use.self s ∈ log → s ∈ Use.selfs log := by
                intro s hs; exact List.mem_filterMap.2 ⟨_, hs, rfl⟩
              simp only [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, List.all_eq_true] at huse
              rcases huse with h | ⟨i, _, h⟩
              · exact ⟨0, fun s hs => by have := mem s hs; rw [h] at this; cases this⟩
              · exact ⟨i, fun s hs => by simpa using h s (mem s hs)⟩
            have key : ∀ N args, MemL p (l.params.map (·.2)) args → csize (nth args i) < N → Holds p l args := by
              intro N
              induction N with
              | zero => intro args _ h; omega
              | succ N ih =>
                intro args ha hN
                have hal := memL_len ha
                simp only [List.length_map] at hal
                obtain ⟨b, hb⟩ := law_bool hp hl ha
                have hcl : ClE (upd names.reverse (nth args.reverse) C.fv) := (show ClE C.fv from cl_fv).upd (revCl (MemL.val ha).2)
                have hgoal : tr [] (upd names.reverse (nth args.reverse) C.fv) goal = tr [] (upd (l.params.map (·.1)).reverse (nth args.reverse) C.fv) l.body := by
                  rw [subst_tr hg]
                  refine tr_congr l.body [] hlf fun z hz _ => ?_
                  rw [get_bindEnv hpn]
                  obtain ⟨j, hj⟩ := idx_some_mem (show z ∈ (l.params.map (·.1)).reverse by simpa using hz)
                  have hjl := idx_lt hj
                  simp only [List.length_reverse, List.length_map] at hjl
                  have hv := trL_vars (ρ := C.fv) hnd (ws := args) (by omega)
                  have hjr : j < (names.map Term.var).reverse.length := by simp; omega
                  simp only [hj, List.getElem?_eq_getElem hjr, upd]
                  have e := congrArg (fun l => nth l.reverse j) hv
                  simp only [trL_eq_map, ← List.map_reverse] at e
                  rw [← e]
                  simp [nth, List.getD_eq_getElem?_getD, show j < names.length by omega]
                have hsat : Sat p { vars := (names.zip (l.params.map (·.2))).reverse, hyps := [], goal := goal, same := names.map fun n => [n], small := names.map fun _ => [] } i (nth args i)
                    (upd names.reverse (nth args.reverse) C.fv) := by
                  refine ⟨⟨hcl, ?_⟩, fun q hq => by (cases hq), ?_, ?_⟩
                  · have := (tyE_nil (p := p) (θ := fun _ => none) (δ := C.fv)).bind (ps := names.zip (l.params.map (·.2))) (us := args) (by
                      simp only [substTy_none]; rw [hz2]; exact ha)
                    rw [hz1] at this
                    intro x T hx
                    have := this x T (by simpa using hx)
                    rwa [substTy_none] at this
                  · intro x hx
                    unfold lst at hx
                    rw [List.getElem?_map] at hx
                    cases hni : names[i]? with
                    | none => rw [hni] at hx; simp at hx
                    | some n =>
                      rw [hni] at hx
                      simp only [Option.map_some, Option.getD_some, List.mem_singleton] at hx; subst hx
                      have hil : i < names.length := by rw [List.getElem?_eq_some_iff] at hni; exact hni.1
                      have := param_val (ps := names.zip (l.params.map (·.2))) (args := args) (i := i) (δ := C.fv) (by rw [hz1]; exact hnd) (by simp [hnl, hal]) (by simp [hnl]; omega)
                      rw [hz1, hni] at this
                      simp only [Option.getD_some] at this
                      exact this
                  · intro x hx
                    unfold lst at hx
                    rw [List.getElem?_map] at hx
                    cases hni : names[i]? with
                    | none => rw [hni] at hx; cases hx
                    | some n => rw [hni] at hx; cases hx
                have huses : Uses p laws l.name i (nth args i) log :=
                  ⟨fun n hn l' hl' => hd n (List.mem_filterMap.2 ⟨_, hn, rfl⟩) l' hl', hi, fun l' hl' args' ha' hs' _ => by
                    rw [hfind] at hl'; cases hl'; exact ih args' ha' (by omega), fun l' hl' q hq => by
                    rw [hfind] at hl'; cases hl'
                    obtain ⟨u, hu, hm⟩ := All2.get? ha (i := i) (a := q.2) (by rw [List.getElem?_map, hq]; rfl)
                    have : nth args i = u := by simp [nth, List.getD_eq_getElem?_getD, hu]
                    rw [this]; exact hm⟩
                have := checkProof_ok hp (E := ⟨p, laws, l.name, ord⟩) rfl hls pf hpf hcok huses hsat b (by rw [hgoal]; exact hb)
                subst this; exact hb
            intro args ha
            exact key _ args ha (Nat.lt_succ_self _)
        · cases h

theorem checkLawProof_ok {ord₀ : List Lin → List C} (hp : checkProg p ord₀ = true) {laws : List Law} {ord : List Lin → List C}
    (hls : ∀ l ∈ laws, FreeIn (fun x => x ∈ l.params.map (·.1)) l.body) {l : Law}
    (hl : checkLaw p l = true) (hfind : laws.find? (·.name == l.name) = some l) {names : List String} {pf : Proof} {deps : List String}
    (h : checkLawProof p laws ord l names pf = some deps) (hd : ∀ n ∈ deps, ∀ l', laws.find? (·.name == n) = some l' → LawTrue p l') : LawTrue p l := by
  simp only [checkLawProof, Option.bind_eq_some_iff] at h
  obtain ⟨names', _, h⟩ := h
  exact checkNamed_ok hp hls hl hfind h hd

/-! ### The whole run -/

theorem restsOn_ok {done : Settled} : {ds r : List String} → restsOn done ds = some r → ∀ d ∈ ds, ∃ e ∈ done, e.1 = d ∧ ∀ a ∈ e.2, a ∈ r
  | [], _, _ => by simp
  | d :: ds, r, h => by
    simp only [restsOn] at h
    split at h
    · next e r' he hr =>
      cases h
      intro x hx
      cases hx with
      | head => exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, fun a ha => List.mem_append_left _ ha⟩
      | tail _ hx =>
        obtain ⟨e', h1, h2, h3⟩ := restsOn_ok hr x hx
        exact ⟨e', h1, h2, fun a ha => List.mem_append_right _ (h3 a ha)⟩
    · cases h

/-- `T n as`: the law `n` is true if the axioms `as` are. -/
theorem settle_ok {acc : List (String × List String)} {T : String → List String → Prop}
    (h : ∀ a ∈ acc, ∀ r : List String, (∀ d ∈ a.2, ∃ as, T d as ∧ ∀ x ∈ as, x ∈ r) → T a.1 r) : ∀ g done, (∀ e ∈ done, T e.1 e.2) → ∀ e ∈ settle acc g done, T e.1 e.2
  | 0, _, hd => hd
  | g + 1, done, hd => by
    refine settle_ok h g _ fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · exact hd e he
    · obtain ⟨a, ha, he⟩ := List.mem_filterMap.1 he
      split at he
      · cases he
      · simp only [Option.map_eq_some_iff] at he
        obtain ⟨r, hr, rfl⟩ := he
        refine h a ha _ fun d hdm => ?_
        obtain ⟨e, h1, h2, h3⟩ := restsOn_ok hr d hdm
        exact ⟨e.2, h2 ▸ hd e h1, fun x hx => List.mem_eraseDups.2 (h3 x hx)⟩

theorem find_unique {laws : List Law} (hn : (laws.map (·.name)).Nodup) {l l' : Law} (h : l ∈ laws) (h' : l' ∈ laws) (e : l.name = l'.name) : l = l' := by
  induction laws with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    cases h with
    | head => cases h' with
      | head => rfl
      | tail _ h' => exact absurd (e ▸ List.mem_map_of_mem h') hn.1
    | tail _ h => cases h' with
      | head => exact absurd (e ▸ List.mem_map_of_mem h) hn.1
      | tail _ h' => exact ih hn.2 h h'

/--
**Soundness.** If the verifier says that a law is proved, resting on the axioms
`as`, and those axioms are true, then the law is true: its statement evaluates
to `true` for all values of its parameter types.
-/
theorem soundness (p : Prog) (laws axioms : List Law) (ord : List Lin → List C) (es : List Entry) {l : Law} (hl : l ∈ laws) {as : List String}
    (h : (l.name, as) ∈ verify p laws axioms ord es) (hax : ∀ a ∈ axioms, a.name ∈ as → LawTrue p a) : LawTrue p l := by
  unfold verify at h
  simp only at h
  split at h
  · next hp =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨hp, hn⟩ := hp
    have hn := nodupB_iff hn
    have h := (List.mem_filter.1 h).1
    generalize hA : axioms.filter (checkLaw p) = ax at h hn
    generalize hL : laws.filter (checkLaw p) = ls at h
    have hlsub : ∀ x ∈ ls, x ∈ laws := fun x hx => by rw [← hL] at hx; exact (List.mem_filter.1 hx).1
    have hasub : ∀ x ∈ ax, x ∈ axioms := fun x hx => by rw [← hA] at hx; exact (List.mem_filter.1 hx).1
    have hwell : ∀ x ∈ ls ++ ax, checkLaw p x = true := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · rw [← hL] at hx; exact (List.mem_filter.1 hx).2
      · rw [← hA] at hx; exact (List.mem_filter.1 hx).2
    have hsub : ∀ x ∈ ls ++ ax, x ∈ laws ++ ax := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (hlsub x hx)
      · exact List.mem_append_right _ hx
    have hfind : ∀ x ∈ ls ++ ax, (ls ++ ax).find? (·.name == x.name) = some x := by
      intro x hx
      cases hf : (ls ++ ax).find? (·.name == x.name) with
      | none => have := List.find?_eq_none.1 hf x hx; simp at this
      | some y => rw [find_unique hn (hsub y (List.mem_of_find?_eq_some hf)) (hsub x hx) (by simpa using List.find?_some hf)]
    have hT : ∃ l', (ls ++ ax).find? (·.name == l.name) = some l' ∧ ((∀ a ∈ axioms, a.name ∈ as → LawTrue p a) → LawTrue p l') := by
      refine settle_ok (T := fun n as => ∃ l', (ls ++ ax).find? (·.name == n) = some l' ∧ ((∀ a ∈ axioms, a.name ∈ as → LawTrue p a) → LawTrue p l')) ?_ _ _ ?_ _ h
      · intro a ha r hdeps
        simp only [accepted, List.mem_filterMap] at ha
        obtain ⟨e, _, he⟩ := ha
        split at he
        · next l' hl' =>
          split at he
          · next hck =>
            simp only [Option.map_eq_some_iff] at he
            obtain ⟨d, hd, rfl⟩ := he
            have hname : l'.name = e.law := by simpa using List.find?_some hl'
            have hlm := List.mem_append_left ax (List.mem_of_find?_eq_some hl')
            refine ⟨l', by rw [← hname]; exact hfind l' hlm, fun hr => ?_⟩
            refine checkLawProof_ok hp (fun x hx => law_free (hwell x hx)) hck (hfind l' hlm) hd fun n hnd l2 hl2 => ?_
            obtain ⟨as', ⟨l3, e3, ht⟩, hsb⟩ := hdeps n hnd
            rw [hl2] at e3; cases e3; exact ht fun a ha hm => hr a ha (hsb _ hm)
          · cases he
        · cases he
      · intro e he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
        exact ⟨a, hfind a (List.mem_append_right _ ha), fun h => h a (hasub a ha) (by simp)⟩
    obtain ⟨l', h1, h2⟩ := hT
    have hm := hsub _ (List.mem_of_find?_eq_some h1)
    have hname : l'.name = l.name := by simpa using List.find?_some h1
    rw [find_unique hn (List.mem_append_left _ hl) hm hname.symm]
    exact h2 hax
  · cases h

/-- Laws whose proofs rest on no axiom are true. -/
theorem soundness_pure (p : Prog) (laws axioms : List Law) (ord : List Lin → List C) (es : List Entry) {l : Law} (hl : l ∈ laws)
    (h : (l.name, []) ∈ verify p laws axioms ord es) : LawTrue p l := soundness p laws axioms ord es hl h (by simp)

end TsProof
