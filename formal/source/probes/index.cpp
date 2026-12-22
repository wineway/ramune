#include <ramune/detail/replication.hpp>

ramune::log_index index(const ramune::detail::replication_window& window,
                        ramune::configuration config, ramune::node_id self,
                        ramune::log_index durable) {
    return window.quorum_index(config, self, durable);
}
