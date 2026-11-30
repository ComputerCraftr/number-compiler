theory Comma_Finite_Transition
  imports Comma_Chart_Arithmetic.Comma_Chart_Arithmetic
begin

text \<open>The bounded macro interface is retained for the finite reference
consumers. Source-owned compositions import the chart arithmetic directly.\<close>

definition comma_finite_macro ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_finite_outcome option" where
  "comma_finite_macro fuel q =
    (case q of (kind,a,r) \<Rightarrow>
      if \<not> comma_boundary_valid q then None
      else comma_finite_run fuel r (comma_finite_initial q))"

definition comma_finite_children ::
  "nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    comma_boundary_state list option" where
  "comma_finite_children fuel q =
    (case q of (kind,a,r) \<Rightarrow>
      case comma_finite_macro fuel q of
        None \<Rightarrow> None
      | Some (Comma_Landmine_At delta) \<Rightarrow> Some []
      | Some (Comma_Fork_At a' delta) \<Rightarrow>
          Some [(Comma_N,a',(r + delta) mod 924),
                (Comma_Z,a',(r + delta) mod 924)])"

definition comma_finite_weighted_macro ::
  "nat \<Rightarrow> nat \<Rightarrow> comma_boundary_state \<Rightarrow>
    (comma_finite_outcome \<times> nat \<times> comma_finite_position) option" where
  "comma_finite_weighted_macro fuel p q =
    (if p < 5 \<or> \<not> comma_boundary_valid q \<or>
        p mod 924 \<noteq> snd (snd q)
     then None
     else comma_finite_weighted_run fuel p (comma_finite_initial q))"

lemma comma_finite_weighted_macro_erasure:
  assumes "5 \<le> p" "p mod 924 = snd (snd q)"
  shows "map_option fst (comma_finite_weighted_macro fuel p q) =
    comma_finite_macro fuel q"
  using assms comma_finite_weighted_erasure[of fuel p "comma_finite_initial q"]
  by (cases q) (simp add: comma_finite_weighted_macro_def
    comma_finite_macro_def)

ML \<open>
  val checked = @{thms comma_finite_weighted_macro_erasure};
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in finite macro";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped finite macro proof" else ();
\<close>

end
