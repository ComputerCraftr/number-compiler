theory Double_Reverse_Seed37_Physical_Cover_Entry
  imports Double_Reverse_Seed37_Physical_Entry.Double_Reverse_Seed37_Physical_Entry
    Double_Reverse_Seed37_Anchor.Double_Reverse_Seed37_Anchor
begin

text \<open>The literal seed entry is bound once to the existing 21-cell
cover. No claim about its next driver, closure, or temporal period is made.\<close>

theorem seed37_3181_initial_cover:
  "seed37_five_admits seed37_five_anchor
    (drop 187 (take 208 (rev seed37_origin)))"
  by (subst seed37_3181_aperture, rule seed37_initial_admitted[unfolded seed37_five_initial_def])

ML \<open>
  val checked = @{thms seed37_3181_initial_cover};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted seed 37 physical cover entry";
\<close>

end
