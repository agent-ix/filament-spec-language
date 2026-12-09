/// A step argument is decoded for the types the evaluator decodes, and
/// the conjunct that reads any other is refused at S3.
#[test]
fn only_the_types_the_evaluator_decodes_are_readable_arguments() {
    assert!(decodable_argument(&ValueType::Boolean));
    assert!(decodable_argument(&ValueType::String));
    assert!(decodable_argument(&ValueType::Integer));
    assert!(!decodable_argument(&ValueType::Uuid));
    assert!(decodable_argument(&ValueType::Option(std::sync::Arc::new(
        ValueType::Boolean
    ))));
    assert!(!decodable_argument(&ValueType::Option(
        std::sync::Arc::new(ValueType::Timestamp)
    )));
}
