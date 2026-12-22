#include <ramune/types.hpp>

bool quorum(ramune::configuration config, ramune::members replies) {
    return config.quorum(replies);
}
ramune::members bit_for(ramune::node_id id) {
    return ramune::bit(id);
}
