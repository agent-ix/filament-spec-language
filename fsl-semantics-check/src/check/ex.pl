undef $/;
my $s = <STDIN>;
# add `exec: &Exec<'_>` after `limits: CheckingLimits,` in the five signatures, and `exec,` after `limits,` in calls
for my $name (qw(check_expression check_postcondition_expression check_clause_expression check_quantity_conversion check_clause_expression_inner)) {
    $s =~ s/(pub fn $name\(|fn $name\()((?:(?!\) ->).)*?\n\s*limits: CheckingLimits,\n)/$1 . $2 . "        exec: &Exec<'_>,\n"/se;
}
print $s;
