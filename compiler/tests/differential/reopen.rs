// Independent reader for snapshots. Never elaborate source or populate objects.
use prism::store::{codec::decode_def, disk::Store};
fn main() {
    let store = Store::open_or_create(std::env::args().nth(1).unwrap()).unwrap();
    let names = store.names().unwrap();
    assert!(!names.is_empty());
    for (name, h) in &names {
        let object = decode_def(&store.get(h).unwrap()).unwrap();
        assert_eq!(&object.contract.to_string(), h);
        assert_eq!(&object.rehash().unwrap().to_string(), h, "{name}");
        for dep in object.dep_hashes {
            assert!(store.has(&dep.to_string()));
            assert!(store.dependents(&dep.to_string()).unwrap().contains(h));
        }
    }
    println!("Verified {} names", names.len());
}
